module
public import ConvexScalarJetBoundedExtensions
public import SupportedFiniteRegularity
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.NNNorm

/-! Actual relative closed-halfspace scalar jets localize by a compact scalar
cutoff. The local scalar derivative, including every face point, is proved
from the real product rule inside the cutoff room and a true zero germ outside
its support. The resulting global continuous jet is Holder with the SAME
exponent; all constants precede the unknown scalar/jet. No open C1 result is
silently applied at the closed interface.
Codex AI; attributed Mathlib product/zero-germ and
the separately reviewed bounded Holder calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_relative_halfspace_cutoff_holder_jet_constant
    {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin (m+1))))
    (χ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (Cχ Cχd Mχ Mχd M N C a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hχH : HolderWith Cχ a χ) (hχdH : HolderWith Cχd a (fderiv ℝ χ))
    (hχM : ∀ x,‖χ x‖ ≤ Mχ) (hχdM : ∀ x,‖fderiv ℝ χ x‖ ≤ Mχd) :
    ∃ A : ℝ≥0,
      ∀ (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (J : EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ),
        LipschitzWith N u → (∀ x,‖u x‖ ≤ M) →
        HolderWith C a J → (∀ x,‖J x‖ ≤ N) →
        (∀ x ∈ U,0 ≤ x (Fin.last m) →
          HasFDerivWithinAt u (J x) {y | 0 ≤ y (Fin.last m)} x) →
        let f := fun x => χ x*u x
        let F := fun x => χ x • J x+u x • fderiv ℝ χ x
        HasCompactSupport f ∧ Continuous F ∧ HolderWith A a F ∧
        (∀ x,‖F x‖ ≤ ((Mχ*N+M*Mχd : ℝ≥0) : ℝ)) ∧
        ∀ x,0 ≤ x (Fin.last m) →
          HasFDerivWithinAt f (F x) {y | 0 ≤ y (Fin.last m)} x := by
  let E := EuclideanSpace ℝ (Fin (m+1))
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let B : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let C1 : ℝ≥0 := ‖B‖₊*(Mχ*C+N*Cχ)
  let C2 : ℝ≥0 := ‖B‖₊*(M*Cχd+Mχd*(N+2*M))
  refine ⟨C1+C2,?_⟩
  intro u J huLip huNorm hJHolder hJNorm hJet f F
  have huHolder := holderWith_of_bounded_lipschitz u N M a ha1 huLip huNorm
  have h1 := holderOnWith_bilinear_of_bounds B Set.univ χ J Cχ C Mχ N a
    (hχH.holderOnWith Set.univ) (hJHolder.holderOnWith Set.univ)
    (fun x _ => hχM x) (fun x _ => hJNorm x)
  have h2 := holderOnWith_bilinear_of_bounds B Set.univ u (fderiv ℝ χ)
    (N+2*M) Cχd M Mχd a (huHolder.holderOnWith Set.univ)
    (hχdH.holderOnWith Set.univ) (fun x _ => huNorm x) (fun x _ => hχdM x)
  have hFHolder : HolderWith (C1+C2) a F := by
    apply holderOnWith_univ.mp
    apply actual_holderOnWith_of_norm_distance_bound
    intro x _hx y _hy
    have h1n : ‖χ x • J x-χ y • J y‖ ≤ (C1 : ℝ)*dist x y^(a : ℝ) := by
      simpa only [B,C1,ContinuousLinearMap.lsmul_apply,dist_eq_norm] using
        h1.dist_le (Set.mem_univ x) (Set.mem_univ y)
    have h2n : ‖u x • fderiv ℝ χ x-u y • fderiv ℝ χ y‖ ≤
        (C2 : ℝ)*dist x y^(a : ℝ) := by
      simpa only [B,C2,ContinuousLinearMap.lsmul_apply,dist_eq_norm] using
        h2.dist_le (Set.mem_univ x) (Set.mem_univ y)
    calc
      ‖F x-F y‖ = ‖(χ x • J x-χ y • J y)+
          (u x • fderiv ℝ χ x-u y • fderiv ℝ χ y)‖ := congrArg norm (by dsimp only [F]; abel)
      _ ≤ _ := norm_add_le _ _
      _ ≤ (C1 : ℝ)*dist x y^(a : ℝ)+(C2 : ℝ)*dist x y^(a : ℝ) := add_le_add h1n h2n
      _ = ((C1+C2 : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by rw [NNReal.coe_add]; ring
  have hCompact : HasCompactSupport f :=
    WeightedCalderon.BoundaryRapid.hasCompactSupport_of_zero_off_compact
      (tsupport χ) hχc f (fun x hx => by
        dsimp only [f]
        rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
  refine ⟨hCompact,hFHolder.continuous ha,hFHolder,?_,?_⟩
  · intro x
    dsimp only [F]
    calc
      ‖χ x • J x+u x • fderiv ℝ χ x‖ ≤
          ‖χ x • J x‖+‖u x • fderiv ℝ χ x‖ := norm_add_le _ _
      _ = ‖χ x‖*‖J x‖+‖u x‖*‖fderiv ℝ χ x‖ := by rw [norm_smul,norm_smul]
      _ ≤ (Mχ : ℝ)*(N : ℝ)+(M : ℝ)*(Mχd : ℝ) := by
        gcongr <;> first | exact hχM x | exact hJNorm x | exact huNorm x | exact hχdM x
      _ = _ := by simp only [NNReal.coe_add,NNReal.coe_mul]
  · intro x hxH
    by_cases hx : x ∈ tsupport χ
    · exact ((hχ.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt).mul
        (hJet x (hχU hx) hxH)
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hDx : fderiv ℝ χ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
      have hF0 : F x = 0 := by simp only [F,hχx,hDx,zero_smul,smul_zero,add_zero]
      rw [hF0]
      have he : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        dsimp only [f]
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he).hasFDerivWithinAt

end WeightedCalderon.CriticalRegularity
