module
public import FullHolderCoordinateJetReadings
public import PDE.Spaces.Sobolev.Extension.C1.Classical
public import Mathlib.Topology.TietzeExtension
/-! Genuine ambient C1 extension of ACTUAL continuous closed-domain first
jets. Scalar Tietze extends each reading; PDEAtlas's real first-jet
reflection/partition theorem constructs the scalar extension. No ambient
jet or extension certificate is an input. Codex AI; cited APIs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

theorem exists_actual_C1_extension_of_closed_coordinate_jet
    {n : ℕ} [Fact (0<n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,(r x : EuclideanSpace ℝ (Fin n))=x)
    (f : C(closure U,ℝ)) (q : Fin n → C(closure U,ℝ))
    (hDer : ∀ x∈U, HasFDerivAt (fun y => f (r y))
      (∑ i : Fin n,q i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (∀ x : closure U,F x=f x) ∧
      (∀ x : closure U,fderiv ℝ F x=
        ∑ i : Fin n,q i x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
  classical
  obtain ⟨f0,hf0⟩ := f.exists_restrict_eq isClosed_closure
  have hqi (i : Fin n) := (q i).exists_restrict_eq isClosed_closure
  choose Q hQ using hqi
  have hf0Read (x : closure U) : f0 x=f x :=
    congrArg (fun H : C(closure U,ℝ) => H x) hf0
  have hQRead (i : Fin n) (x : closure U) : Q i x=q i x :=
    congrArg (fun H : C(closure U,ℝ) => H x) (hQ i)
  let D : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin n,Q i x • EuclideanSpace.proj i
  have hDC : Continuous D := by
    apply continuous_finset_sum
    intro i hi
    exact (Q i).continuous.smul continuous_const
  have hDEq (x : EuclideanSpace ℝ (Fin n)) (hx : x∈U) :
      D x=∑ i : Fin n,q i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have he := hQRead i (r x)
    rw [hR x hx] at he
    rw [he]
  have hFder : ∀ x∈U,HasFDerivAt f0 (D x) x := by
    intro x hx
    have heq : (f0 : EuclideanSpace ℝ (Fin n) → ℝ)=ᶠ[𝓝 x]
        (fun y => f (r y)) := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      have he := hf0Read (r y)
      rw [hR y hy] at he
      exact he
    rw [hDEq x hx]
    exact (hDer x hx).congr_of_eventuallyEq heq
  obtain ⟨F,hF,hFc,hFRead⟩ :=
    SobolevSpace.Extension.C1.exists_contDiff_one_extension_of_continuous_jet
      f0.continuous hDC hFder
  have hFcl : ∀ x∈closure U,F x=f0 x :=
    closure_minimal hFRead (isClosed_eq hF.continuous f0.continuous)
  have hFD : ∀ x∈U,fderiv ℝ F x=D x := by
    intro x hx
    have heq : F=ᶠ[𝓝 x] f0 := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact hFRead hy
    exact ((hFder x hx).congr_of_eventuallyEq heq).fderiv
  have hFDcl : ∀ x∈closure U,fderiv ℝ F x=D x :=
    closure_minimal hFD (isClosed_eq (hF.continuous_fderiv (by norm_num)) hDC)
  refine ⟨F,hF,hFc,?_,?_⟩
  · intro x
    exact (hFcl x x.property).trans (hf0Read x)
  · intro x
    rw [hFDcl x x.property]
    exact Finset.sum_congr rfl (fun i hi => by rw [hQRead i x])

end WeightedCalderon.HolderBanach
end
