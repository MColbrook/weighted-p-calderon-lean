module
public import FiniteCompactSmoothPartition
public import SmoothCompactHolderBounds
public import FiniteScalarC1HolderAssembly
import Mathlib.Tactic
/-! Construct ONE compact ambient scalar C1/Holder extension from an actual
finite bounded convex open cover of a compact Euclidean set. The smooth
partition and all cutoff constants are constructed, not supplied. Both global
constants precede EVERY scalar family and original source function.
Reuses the attributed actual Mathlib partition construction, compact smooth
cutoff estimates and genuine supported scalar C1 assembly. Codex AI.
Actual local C1/norm/Holder bounds remain explicit hypotheses; this theorem
does not assert that an original PDE has those local bounds. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000

theorem exists_uniform_finite_cover_scalar_C1_holder_extension
    {n : ℕ} {I : Type*} [Fintype I]
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (U : I → Set (EuclideanSpace ℝ (Fin n)))
    (hU : ∀ i,IsOpen (U i)) (hUb : ∀ i,Bornology.IsBounded (U i))
    (hConv : ∀ i,Convex ℝ (U i)) (hCover : K⊆⋃ i,U i)
    (Mf Mfd Cf : I → ℝ≥0) (a : ℝ≥0) (ha : a≤1) :
    ∃ A D : ℝ≥0,∀ (f : I → EuclideanSpace ℝ (Fin n) → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i,ContDiffOn ℝ 1 (f i) (U i) ∧
        (∀ x∈U i,‖f i x‖≤(Mf i : ℝ)) ∧
        (∀ x∈U i,‖fderiv ℝ (f i) x‖≤(Mfd i : ℝ)) ∧
        HolderOnWith (Cf i) a (fderiv ℝ (f i)) (U i)) →
      (∀ i x,x∈K → x∈U i → f i x=u x) →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ EqOn v u K ∧
        (∀ x,‖fderiv ℝ v x‖≤(D : ℝ)) ∧
        HolderWith A a (fderiv ℝ v) := by
  classical
  obtain ⟨χ,hχ,hSum⟩ := exists_actual_finite_compact_smooth_partition K hK U hU hUb hCover
  have hBounds (i : I) := exists_smooth_compact_scalar_cutoff_bounds
    (χ i) (hχ i).1 (hχ i).2.1 a ha
  choose Cχ Cχd Mχ Mχd hχH hχdH hχM hχdM using hBounds
  obtain ⟨A,hA⟩ := exists_uniform_finite_scalar_C1_holder_assembly K U hU hConv χ
    (fun i => (hχ i).1.of_le (by simp)) (fun i => (hχ i).2.1)
    (fun i => (hχ i).2.2) hSum Cχ Cχd Mχ Mχd Mf Mfd Cf a ha
    hχH hχdH hχM hχdM
  refine ⟨A,∑ i,(Mχ i*Mfd i+Mf i*Mχd i),?_⟩
  intro f u hLocal hAgree
  have hActive (i : I) (x : EuclideanSpace ℝ (Fin n)) (hx : x∈K)
      (hχx : χ i x≠0) : f i x=u x := by
    exact hAgree i x hx ((hχ i).2.2 (subset_closure hχx))
  obtain ⟨v,_hvSum,hvC,hvComp,hvEq,hvD,hvH⟩ := hA f u hLocal hActive
  exact ⟨v,hvC,hvComp,hvEq,hvD,hvH⟩

end WeightedCalderon.CriticalRegularity
