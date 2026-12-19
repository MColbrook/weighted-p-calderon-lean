module

public import GeometricBoundary
public import SourceExtension
public import CappedBoundaryBarrierCalculus

/-!
# Actual compact smooth inward defining functions near physical boundary points

The manuscript's genuine local smooth defining function is localized by
an actual compact smooth cutoff.  Its inward sign, zero boundary values
and nonzero true gradient are derived on a whole open physical window.
No defining function, noncriticality or distance/barrier geometry is added
as a source hypothesis.  Quantitative radius/jet budgets are separate.
Author: Codex AI.  Reuse: actual defining-function
smooth-domain model, Mathlib smooth cutoff/closure/Riesz calculus, and
Alejandro Soto Franco's attributed smooth cutoff theorem as assembled in
SourceExtension; the zero-extension multiplication proof is adapted from
the project's ParametricLocal localization proof.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric WeightedCalderon.WeakProblem
open scoped Topology ContDiff InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_cutoff_local_scalar
    (O : Set E) (hO : IsOpen O) (χ f : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (fun x => χ x*f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds hx))
  · have houtside : x ∉ tsupport χ := fun h => hx (hχO h)
    have hzero : (fun y => χ y*f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds houtside] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x).congr_of_eventuallyEq hzero

theorem continuous_inward_function_zero_on_frontier
    (Ω O : Set E) (hΩ : IsOpen Ω) (hO : IsOpen O) (r : E → ℝ) (hr : Continuous r)
    (hset : O ∩ Ω=O ∩ {y | 0 < r y}) :
    ∀ x ∈ O ∩ frontier Ω,r x=0 := by
  intro x hx
  have hnot : x ∉ Ω := by
    intro hxΩ
    exact hx.2.2 (by simpa only [hΩ.interior_eq] using hxΩ)
  have hnonpos : r x ≤ 0 := by
    by_contra! hpos
    have hin : x ∈ O ∩ Ω := hset.symm ▸ (show x ∈ O ∩ {y | 0 < r y} from ⟨hx.1,hpos⟩)
    exact hnot hin.2
  have hnonneg : 0 ≤ r x := by
    by_contra! hneg
    let N := O ∩ {y | r y < 0}
    have hN : IsOpen N := hO.inter (hr.isOpen_preimage _ isOpen_Iio)
    obtain ⟨y,hyN,hyΩ⟩ := mem_closure_iff.mp hx.2.1 N hN ⟨hx.1,hneg⟩
    have hin : y ∈ O ∩ {z | 0 < r z} := hset ▸ (show y ∈ O ∩ Ω from ⟨hyN.1,hyΩ⟩)
    have hypos : 0 < r y := hin.2
    have hyneg : r y < 0 := hyN.2
    exact lt_asymm hypos hyneg
  exact le_antisymm hnonpos hnonneg

theorem exists_actual_smooth_inward_defining_window {n : ℕ}
    (D : SmoothBoundedDomain n) (P : Space n) (hP : P ∈ frontier (D.carrier : Set (Space n))) :
    ∃ (r : Space n → ℝ) (O : Set (Space n)),
      ContDiff ℝ ∞ r ∧ HasCompactSupport r ∧ IsOpen O ∧ P ∈ O ∧
      r P=0 ∧ gradient r P ≠ 0 ∧
      O ∩ (D.carrier : Set (Space n))=O ∩ {y | 0 < r y} ∧
      (∀ x ∈ O ∩ frontier (D.carrier : Set (Space n)),r x=0) := by
  obtain ⟨U,hPU,ρ,hρ,hρ0,hreg,hset⟩ := D.smoothBoundary P hP
  obtain ⟨χ,O,hχ,hχc,hχU,hO,hPO,hOU,hχone,_⟩ := Extension.exists_cutoff_one_near_compact
    ({P} : Set (Space n)) (U : Set (Space n)) isCompact_singleton U.isOpen (singleton_subset_iff.mpr hPU)
  let r : Space n → ℝ := fun x => -(χ x*ρ x)
  have hr : ContDiff ℝ ∞ r := (contDiff_cutoff_local_scalar U U.isOpen χ ρ hχ hχU hρ).neg
  have hsupp : HasCompactSupport r := by
    apply hχc.of_isClosed_subset (isClosed_tsupport r)
    apply closure_mono
    intro x hx
    change χ x ≠ 0
    intro hz
    exact hx (by simp only [r,hz,zero_mul,neg_zero])
  have hEq : EqOn r (fun x => -ρ x) O := by
    intro x hx
    simp only [r,hχone hx,one_mul]
  have hPOr : P ∈ O := hPO (mem_singleton P)
  have hρD : DifferentiableAt ℝ ρ P :=
    (hρ.contDiffAt (U.isOpen.mem_nhds hPU)).differentiableAt (by simp)
  have hreg' : fderiv ℝ ρ P ≠ 0 := by
    simpa only [fderivWithin_of_isOpen U.isOpen hPU] using hreg
  have hEv : r =ᶠ[𝓝 P] (fun x => -ρ x) := by
    filter_upwards [hO.mem_nhds hPOr] with x hx
    exact hEq hx
  have hD : fderiv ℝ r P=-(fderiv ℝ ρ P) := by
    rw [hEv.fderiv_eq]
    exact hρD.hasFDerivAt.neg.fderiv
  have hgrad : gradient r P ≠ 0 := by
    intro hz
    have hDzero : fderiv ℝ r P=0 := by rw [← toDual_gradient,hz,map_zero]
    rw [hD,neg_eq_zero] at hDzero
    exact hreg' hDzero
  have hsetr : O ∩ (D.carrier : Set (Space n))=O ∩ {y | 0 < r y} := by
    ext x
    constructor
    · intro hx
      have hin : x ∈ (U : Set (Space n)) ∩ {y | ρ y < 0} :=
        hset ▸ (show x ∈ (U : Set (Space n)) ∩ (D.carrier : Set (Space n)) from ⟨hOU hx.1,hx.2⟩)
      have hhρ : ρ x < 0 := hin.2
      have he : r x = -ρ x := hEq hx.1
      refine ⟨hx.1,?_⟩
      change 0 < r x
      rw [he]
      exact neg_pos.mpr hhρ
    · intro hx
      have hh : 0 < r x := hx.2
      have he : r x = -ρ x := hEq hx.1
      rw [he] at hh
      have hin : x ∈ (U : Set (Space n)) ∩ {y | ρ y < 0} := ⟨hOU hx.1,neg_pos.mp hh⟩
      exact ⟨hx.1,(show x ∈ (U : Set (Space n)) ∩ (D.carrier : Set (Space n)) from hset.symm ▸ hin).2⟩
  refine ⟨r,O,hr,hsupp,hO,hPOr,?_,hgrad,hsetr,?_⟩
  · calc
      r P = -ρ P := hEq hPOr
      _ = 0 := by rw [hρ0,neg_zero]
  · exact continuous_inward_function_zero_on_frontier D.carrier O D.carrier.isOpen hO r hr.continuous hsetr

end WeightedCalderon.CriticalRegularity
