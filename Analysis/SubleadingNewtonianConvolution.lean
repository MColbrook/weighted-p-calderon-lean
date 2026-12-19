module
public import SubleadingPowerProduct
public import RieszOneUniformMass
import Mathlib.Tactic
/-! Actual integrability and a uniform subleading Newtonian convolution bound.
For n=m+3, the two Riesz-2 kernels have bounded-ball convolution at most
C/dist(x,q)^m. Its normalized size is at most C*dist(x,q).
This weaker estimate suffices for the Newtonian leading-ratio limit in
EVERY n>=3, without a supplied integral or integrability certificate.
The proof uses the actual Riesz-1 masses, triangle/power majorant and
Mathlib's ordinary Bochner domination. New argument: Codex AI.
Mathlib Apache-2.0; no PDE point-source or Green identity is claimed here. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+3))

theorem exists_subleading_newtonian_product_bound
    (R : ℝ) (hR : 0≤R) :
    ∃ C : ℝ,0≤C ∧ ∀ x ∈ closedBall (0 : E) R,
      ∀ q ∈ closedBall (0 : E) R,x≠q →
      IntegrableOn (fun y : E =>
        ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹) (closedBall (0 : E) R) ∧
      (∫ y in closedBall (0 : E) R,
        ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹)≤C/(dist x q)^m := by
  obtain ⟨I,hI,hMass⟩ := exists_uniform_inverse_distance_closedBall_mass
    (n := m+3) (by omega) (m+2) (by omega) R hR
  refine ⟨(2 : ℝ)^(m+1)*I,by positivity,?_⟩
  intro x hx q hq hxq
  have hiX := (hMass x hx).1
  have hiQ := (hMass q hq).1
  let D : ℝ := (2/dist x q)^m
  let F : E → ℝ := fun y =>
    ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹
  have hD : 0≤D := by dsimp only [D];positivity
  have hF : Measurable F := by dsimp only [F];fun_prop
  have hPos (y : E) : 0≤F y := by dsimp only [F];positivity
  have hPoint (y : E) :
      F y≤D*(((dist y x)^(m+2))⁻¹+((dist y q)^(m+2))⁻¹) := by
    have hh := newtonian_product_le_riesz_one_sum m x q y hxq
    rw [dist_comm x y] at hh
    exact hh
  have hMajor := (hiX.add hiQ).const_mul D
  have hInt : IntegrableOn F (closedBall (0 : E) R) :=
    hMajor.mono' hF.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hPos y)];exact hPoint y)
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ y in closedBall (0 : E) R,
        D*(((dist y x)^(m+2))⁻¹+((dist y q)^(m+2))⁻¹) :=
      integral_mono hInt hMajor hPoint
    _ = D*((∫ y in closedBall (0 : E) R,((dist y x)^(m+2))⁻¹)+
        (∫ y in closedBall (0 : E) R,((dist y q)^(m+2))⁻¹)) := by
      rw [integral_const_mul,integral_add hiX hiQ]
    _ ≤ D*(I+I) :=
      mul_le_mul_of_nonneg_left (add_le_add (hMass x hx).2 (hMass q hq).2) hD
    _ = (2 : ℝ)^(m+1)*I/(dist x q)^m := by
      dsimp only [D]
      rw [div_pow,pow_succ]
      ring

theorem exists_normalized_newtonian_product_bound
    (R : ℝ) (hR : 0≤R) :
    ∃ C : ℝ,0≤C ∧ ∀ x ∈ closedBall (0 : E) R,
      ∀ q ∈ closedBall (0 : E) R,x≠q →
      IntegrableOn (fun y : E =>
        ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹) (closedBall (0 : E) R) ∧
      (dist x q)^(m+1)*(∫ y in closedBall (0 : E) R,
        ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹)≤C*dist x q := by
  obtain ⟨C,hC,hBound⟩ := exists_subleading_newtonian_product_bound R hR
  refine ⟨C,hC,?_⟩
  intro x hx q hq hxq
  obtain ⟨hi,hb⟩ := hBound x hx q hq hxq
  have hd : 0<dist x q := dist_pos.mpr hxq
  refine ⟨hi,?_⟩
  calc
    _ ≤ (dist x q)^(m+1)*(C/(dist x q)^m) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg dist_nonneg _)
    _ = C*dist x q := by
      rw [pow_succ]
      field_simp [hd.ne']

end WeightedCalderon.DistributionRegularity
