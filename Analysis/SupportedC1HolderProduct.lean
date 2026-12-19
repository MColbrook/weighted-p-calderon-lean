module
public import SupportedFiniteRegularity
public import LocalBoundedHolder
public import SupportedHolderPatch
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic
/-! ONE actual supported scalar C1 extension with uniform global derivative Holder.
The fixed cutoff has actual norm/Holder bounds; every unknown has actual local
C1 and norm/Holder bounds on the given convex open room. All output constants
precede the unknown. Reuse attributed supported gluing/Holder calculus and pinned
Mathlib real mean-value and exact Frechet product rule. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem exists_uniform_supported_C1_holder_product
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (hConv : Convex ℝ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ⊆U)
    (Cχ Cχd Mχ Mχd Mf Mfd Cf a : ℝ≥0) (ha : a≤1)
    (hχH : HolderWith Cχ a χ) (hχdH : HolderWith Cχd a (fderiv ℝ χ))
    (hχM : ∀ x,‖χ x‖≤(Mχ : ℝ)) (hχdM : ∀ x,‖fderiv ℝ χ x‖≤(Mχd : ℝ)) :
    ∃ A : ℝ≥0,∀ f : E → ℝ,
      ContDiffOn ℝ 1 f U →
      (∀ x∈U,‖f x‖≤(Mf : ℝ)) →
      (∀ x∈U,‖fderiv ℝ f x‖≤(Mfd : ℝ)) →
      HolderOnWith Cf a (fderiv ℝ f) U →
      ContDiff ℝ 1 (fun x => χ x*f x) ∧
      HasCompactSupport (fun x => χ x*f x) ∧
      (∀ x,‖fderiv ℝ (fun y => χ y*f y) x‖≤
        ((Mχ*Mfd+Mf*Mχd : ℝ≥0) : ℝ)) ∧
      HolderWith A a (fderiv ℝ (fun x => χ x*f x)) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let B : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let C1 : ℝ≥0 := ‖B‖₊*(Mχ*Cf+Mfd*Cχ)
  let C2 : ℝ≥0 := ‖B‖₊*(Mf*Cχd+Mχd*(Mfd+2*Mf))
  let D : ℝ≥0 := Mχ*Mfd+Mf*Mχd
  obtain ⟨A,hPatch⟩ := exists_uniform_supported_holder_constant (F := E →L[ℝ] ℝ)
    (tsupport χ) U Set.univ hχc hU hχU (C1+C2) a D
  refine ⟨A,?_⟩
  intro f hf hMf hMfd hfH
  obtain ⟨hProd,hComp,hSupp,hDerSupp⟩ :=
    supported_contDiff_scalar_product 1 U hU χ f hχ hχc hχU hf
  have hDiff : ∀ x∈U,DifferentiableAt ℝ f x :=
    fun x hx => (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hDχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hDerivative (x : E) (hx : x∈U) :
      fderiv ℝ (fun y => χ y*f y) x=χ x • fderiv ℝ f x+f x • fderiv ℝ χ x :=
    fderiv_fun_mul (hDχ x) (hDiff x hx)
  have hfLip : LipschitzOnWith Mfd f U :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le hDiff
      (fun x hx => by exact_mod_cast hMfd x hx) hConv
  have hfValueH := holderOnWith_of_bounded_lipschitzOn f U Mfd Mf a ha hfLip hMf
  have h1 := holderOnWith_bilinear_of_bounds B U χ (fderiv ℝ f)
    Cχ Cf Mχ Mfd a (hχH.holderOnWith U) hfH (fun x _ => hχM x) hMfd
  have h2 := holderOnWith_bilinear_of_bounds B U f (fderiv ℝ χ)
    (Mfd+2*Mf) Cχd Mf Mχd a hfValueH (hχdH.holderOnWith U) hMf
      (fun x _ => hχdM x)
  have hBound (x : E) (hx : x∈U) :
      ‖fderiv ℝ (fun y => χ y*f y) x‖≤(D : ℝ) := by
    rw [hDerivative x hx]
    calc
      _ ≤ ‖χ x • fderiv ℝ f x‖+‖f x • fderiv ℝ χ x‖ := norm_add_le _ _
      _ = ‖χ x‖*‖fderiv ℝ f x‖+‖f x‖*‖fderiv ℝ χ x‖ := by rw [norm_smul,norm_smul]
      _ ≤ (Mχ : ℝ)*(Mfd : ℝ)+(Mf : ℝ)*(Mχd : ℝ) := by
        gcongr <;> first | exact hχM x | exact hMfd x hx | exact hMf x hx | exact hχdM x
      _ = (D : ℝ) := by simp only [D,NNReal.coe_add,NNReal.coe_mul]
  have hZeroD : ∀ x,x∉tsupport χ → fderiv ℝ (fun y => χ y*f y) x=0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hDerSupp h))
  have hGlobalBound (x : E) :
      ‖fderiv ℝ (fun y => χ y*f y) x‖≤(D : ℝ) := by
    by_cases hx : x∈tsupport χ
    · exact hBound x (hχU hx)
    · rw [hZeroD x hx,norm_zero]; exact D.coe_nonneg
  have hLocal : HolderOnWith (C1+C2) a (fderiv ℝ (fun x => χ x*f x)) U := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have h1n : ‖χ x • fderiv ℝ f x-χ y • fderiv ℝ f y‖≤
        (C1 : ℝ)*dist x y^(a : ℝ) := by
      simpa only [B,C1,ContinuousLinearMap.lsmul_apply,dist_eq_norm] using h1.dist_le hx hy
    have h2n : ‖f x • fderiv ℝ χ x-f y • fderiv ℝ χ y‖≤
        (C2 : ℝ)*dist x y^(a : ℝ) := by
      simpa only [B,C2,ContinuousLinearMap.lsmul_apply,dist_eq_norm] using h2.dist_le hx hy
    rw [hDerivative x hx,hDerivative y hy]
    calc
      _ = ‖(χ x • fderiv ℝ f x-χ y • fderiv ℝ f y)+
          (f x • fderiv ℝ χ x-f y • fderiv ℝ χ y)‖ := congrArg norm (by abel)
      _ ≤ ‖χ x • fderiv ℝ f x-χ y • fderiv ℝ f y‖+
          ‖f x • fderiv ℝ χ x-f y • fderiv ℝ χ y‖ := norm_add_le _ _
      _ ≤ (C1 : ℝ)*dist x y^(a : ℝ)+(C2 : ℝ)*dist x y^(a : ℝ) := add_le_add h1n h2n
      _ = ((C1+C2 : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by rw [NNReal.coe_add];ring
  refine ⟨hProd,hComp,hGlobalBound,holderOnWith_univ.mp ?_⟩
  apply hPatch _ hZeroD (fun x _ => hGlobalBound x)
  simpa only [Set.univ_inter] using hLocal

end WeightedCalderon.CriticalRegularity
