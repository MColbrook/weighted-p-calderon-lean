module
public import ActualJointChartLinearDataSmooth
public import ActualCompactJointScalarFiniteHolderReading
/-! ONE finite-order actual Ck/top-jet Holder family for the literal
linearized state coefficients and tangential loads, with ONE actual OPEN
matching room around the compact window. Genuine scalar extensions and
finite sums/intersections construct all fields and common bounds. No
coefficient/load derivative certificate is assumed. k=0 is included.
Codex AI; attributed genuine project finite composition/cutoff calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_finite_holder_joint_linear_data_readings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : E → X × X) (hg : ContDiff ℝ r g)
    (Cg a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hDg : HolderOnWith Cg a (iteratedFDeriv ℝ r g) K)
    (B : X × X → X) (f : X × X → ℝ) (O : Set (X × X))
    (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hf : ContDiffOn ℝ ∞ f O)
    (hRange : MapsTo g K O) (k : Fin n) :
    ∃ (A : Fin n → Fin n → E → ℝ) (L : Fin n → E → ℝ) (C : ℝ≥0) (V : Set E),
      IsOpen V ∧ K ⊆ V ∧ MapsTo g V O ∧
      (∀ i j,ContDiff ℝ r (A i j) ∧ HolderOnWith C a (iteratedFDeriv ℝ r (A i j)) K ∧
        EqOn (A i j) ((actualJointStateCoefficient B i j) ∘ g) V) ∧
      ∀ i,ContDiff ℝ r (L i) ∧ HolderOnWith C a (iteratedFDeriv ℝ r (L i)) K ∧
        EqOn (L i) ((actualJointTangentialLoad B f k i) ∘ g) V := by
  classical
  let I := (Fin n × Fin n) ⊕ Fin n
  let joint : I → (X × X → ℝ) := fun t => match t with
    | Sum.inl ij => actualJointStateCoefficient B ij.1 ij.2
    | Sum.inr i => actualJointTangentialLoad B f k i
  have hSmooth : ∀ t,ContDiffOn ℝ ∞ (joint t) O := by
    intro t
    cases t with
    | inl ij => exact actual_joint_state_coefficient_smooth_on_open B O hO hB ij.1 ij.2
    | inr i => exact actual_joint_tangential_load_smooth_on_open B f O hO hB hf k i
  have hEx (t : I) :=
    exists_actual_finite_holder_joint_scalar_reading_on_compact r K hK hConv g hg Cg a ha ha1 hDg
      (joint t) O hO (hSmooth t) hRange
  choose v cost U hCont hHolder hOpen hKU hMap hEq using hEx
  let C : ℝ≥0 := ∑ t : I,cost t
  let V : Set E := (g ⁻¹' O) ∩ (⋂ t : I,U t)
  have hV : IsOpen V :=
    (hO.preimage hg.continuous).inter (isOpen_iInter_of_finite hOpen)
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨hRange hx,mem_iInter.mpr (fun t => hKU t hx)⟩
  have hAll (t : I) : ContDiff ℝ r (v t) ∧
      HolderOnWith C a (iteratedFDeriv ℝ r (v t)) K ∧ EqOn (v t) ((joint t) ∘ g) V := by
    have hCost : cost t ≤ C :=
      Finset.single_le_sum (fun j hj => (by positivity : (0 : ℝ≥0) ≤ cost j))
        (Finset.mem_univ t)
    refine ⟨hCont t,(hHolder t).mono_const hCost,?_⟩
    exact (hEq t).mono (fun x hx => mem_iInter.mp hx.2 t)
  refine ⟨(fun i j => v (Sum.inl (i,j))),(fun i => v (Sum.inr i)),C,V,hV,hKV,
    (fun x hx => hx.1),?_,?_⟩
  · intro i j
    exact hAll (Sum.inl (i,j))
  · intro i
    exact hAll (Sum.inr i)

end WeightedCalderon.CriticalRegularity
