module
public import SupportedC1HolderProduct
public import FiniteHolderSum
public import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic
/-! ONE actual ambient scalar C1/Holder extension from a finite weighted local
family. Output constants precede EVERY scalar family and source function.
The actual sum-one and local equality hypotheses are explicit; finite compact
smooth partitions are constructed separately from actual finite covers.
Reuse attributed supported C1 products and finite Holder sums; pinned Mathlib
finite derivatives, smoothness and compact support. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000

theorem exists_uniform_finite_scalar_C1_holder_assembly
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (S : Set E) (U : I → Set E)
    (hU : ∀ i,IsOpen (U i)) (hConv : ∀ i,Convex ℝ (U i))
    (χ : I → E → ℝ)
    (hχ : ∀ i,ContDiff ℝ 1 (χ i)) (hχc : ∀ i,HasCompactSupport (χ i))
    (hχU : ∀ i,tsupport (χ i)⊆U i)
    (hSum : ∀ x∈S,∑ i,χ i x=1)
    (Cχ Cχd Mχ Mχd Mf Mfd Cf : I → ℝ≥0) (a : ℝ≥0) (ha : a≤1)
    (hχH : ∀ i,HolderWith (Cχ i) a (χ i))
    (hχdH : ∀ i,HolderWith (Cχd i) a (fderiv ℝ (χ i)))
    (hχM : ∀ i x,‖χ i x‖≤(Mχ i : ℝ))
    (hχdM : ∀ i x,‖fderiv ℝ (χ i) x‖≤(Mχd i : ℝ)) :
    ∃ A : ℝ≥0,∀ (f : I → E → ℝ) (u : E → ℝ),
      (∀ i,ContDiffOn ℝ 1 (f i) (U i) ∧
        (∀ x∈U i,‖f i x‖≤(Mf i : ℝ)) ∧
        (∀ x∈U i,‖fderiv ℝ (f i) x‖≤(Mfd i : ℝ)) ∧
        HolderOnWith (Cf i) a (fderiv ℝ (f i)) (U i)) →
      (∀ i x,x∈S → χ i x≠0 → f i x=u x) →
      ∃ v : E → ℝ,
        v=(fun x => ∑ i,χ i x*f i x) ∧
        ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ EqOn v u S ∧
        (∀ x,‖fderiv ℝ v x‖≤
          ((∑ i,(Mχ i*Mfd i+Mf i*Mχd i) : ℝ≥0) : ℝ)) ∧
        HolderWith A a (fderiv ℝ v) := by
  classical
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  have hConstants (i : I) := exists_uniform_supported_C1_holder_product
    (U i) (hU i) (hConv i) (χ i) (hχ i) (hχc i) (hχU i)
    (Cχ i) (Cχd i) (Mχ i) (Mχd i) (Mf i) (Mfd i) (Cf i) a ha
    (hχH i) (hχdH i) (hχM i) (hχdM i)
  choose A hA using hConstants
  refine ⟨∑ i,A i,?_⟩
  intro f u hLocal hAgree
  have hPiece (i : I) := hA i (f i) (hLocal i).1 (hLocal i).2.1
    (hLocal i).2.2.1 (hLocal i).2.2.2
  let v : E → ℝ := fun x => ∑ i,χ i x*f i x
  have hvC : ContDiff ℝ 1 v := ContDiff.sum (fun i _ => (hPiece i).1)
  have hvComp : HasCompactSupport v := by
    have hFun : (∑ i : I,(fun x => χ i x*f i x))=v := by
      funext x
      simp only [Finset.sum_apply,v]
    rw [←hFun]
    exact HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => (hPiece i).2.1)
  have hDer (x : E) :
      fderiv ℝ v x=∑ i,fderiv ℝ (fun y => χ i y*f i y) x := by
    exact fderiv_fun_sum (fun i _ => ((hPiece i).1.differentiable (by norm_num)) x)
  have hDerEq : fderiv ℝ v=(fun x => ∑ i,fderiv ℝ (fun y => χ i y*f i y) x) :=
    funext hDer
  refine ⟨v,rfl,hvC,hvComp,?_,?_,?_⟩
  · intro x hx
    change (∑ i,χ i x*f i x)=u x
    calc
      _ = ∑ i,χ i x*u x := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hz : χ i x=0
        · simp only [hz,zero_mul]
        · rw [hAgree i x hx hz]
      _ = (∑ i,χ i x)*u x := by rw [Finset.sum_mul]
      _ = u x := by rw [hSum x hx,one_mul]
  · intro x
    rw [hDer]
    calc
      _ ≤ ∑ i,‖fderiv ℝ (fun y => χ i y*f i y) x‖ := norm_sum_le _ _
      _ ≤ ∑ i,((Mχ i*Mfd i+Mf i*Mχd i : ℝ≥0) : ℝ) :=
        Finset.sum_le_sum (fun i _ => (hPiece i).2.2.1 x)
      _ = _ := by simp only [NNReal.coe_sum]
  · rw [hDerEq]
    exact holderWith_finset_sum Finset.univ
      (fun i => fderiv ℝ (fun y => χ i y*f i y)) A a
      (fun i _ => (hPiece i).2.2.2)

end WeightedCalderon.CriticalRegularity
