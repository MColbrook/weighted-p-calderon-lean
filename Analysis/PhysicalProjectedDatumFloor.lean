module
public import PhysicalProjectedDatumDerivative
public import LargeDatumReferenceRange
import Mathlib.Tactic

/-! A genuine physical projected-DATUM derivative floor from a large tangent datum.
The actual inverse-chart derivative norm is bounded by compactness BEFORE all
amplitudes and moving centres. The existing smooth coordinate difference budget
and Euclidean norm/component argument transport the true large face datum to
its OWN projected point. Actual nonlinear chart derivative cancellation then
bounds the true physical scalar derivative. No unknown-gradient positivity is
asserted here. Codex AI; the component argument reuses
the accepted LargeDatumReferenceRange proof and attributed Mathlib calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_actual_physical_projected_datum_derivative_floor
    {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun y => E y))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (Kphys Kdatum : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆E.source)
    (hKdatum : IsCompact Kdatum)
    (a : ℝ) (ha : 0<a) :
    ∃ aPhysical Cscale : ℝ,0<aPhysical ∧ 0<Cscale ∧
      ∀ (amp : ℝ),0<amp →
      ∀ P∈Kdatum,∀ r : ℝ,0<r → r≤1 → Cscale*r≤amp →
      a*amp≤‖smoothTangentDatumField f (Fin.last m) P‖ →
      ∀ x∈Kphys,
      dist (joinTangentialNormal ((splitTangentialNormal (E x)).1,0)) P≤r →
      ∀ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      F=ᶠ[nhds x] (fun y =>
        f (joinTangentialNormal ((splitTangentialNormal (E y)).1,0))) →
      aPhysical*amp≤‖fderiv ℝ F x‖ := by
  have hI : Continuous (fun x =>
      fderiv ℝ (fun y => E.symm y) (E x)) :=
    (hEi.continuous_fderiv (by simp)).comp hE.continuous
  obtain ⟨BI,hBI⟩ := hKphys.exists_bound_of_continuousOn hI.continuousOn
  let B : ℝ := max BI 1
  have hB : 0<B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hInvBound : ∀ x∈Kphys,‖fderiv ℝ (fun y => E.symm y) (E x)‖≤B :=
    fun x hx => (hBI x hx).trans (le_max_left _ _)
  obtain ⟨Cf,hCf,hDiff⟩ :=
    exists_actual_smooth_datum_component_difference_budget f hf Kdatum hKdatum
  let s : ℝ := Real.sqrt ((m+1 : ℕ) : ℝ)
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  let κ : ℝ := a/(4*s)
  have hκ : 0<κ := by dsimp [κ]; positivity
  let Cscale : ℝ := Cf+Cf/κ+1
  have hCscale : 0<Cscale := by dsimp [Cscale]; positivity
  have hDivC : Cf/κ≤Cscale := by dsimp [Cscale]; linarith only [hCf]
  refine ⟨κ/B,Cscale,div_pos hκ hB,hCscale,?_⟩
  intro amp hamp P hP r hr hr1 hScale hLarge x hx hNear F hF
  have hCRκ : Cf*r≤κ*amp := by
    have hh := (mul_le_mul_of_nonneg_right hDivC hr.le).trans hScale
    have he : Cf/κ*r=(Cf*r)/κ := by ring
    rw [he] at hh
    nlinarith only [(div_le_iff₀ hκ).mp hh]
  have hOneLarge : ∃ i : Fin (m+1),2*κ*amp < |smoothTangentDatumField f (Fin.last m) P i| := by
    by_contra h
    have hAll : ∀ i,|smoothTangentDatumField f (Fin.last m) P i|≤2*κ*amp :=
      fun i => le_of_not_gt (fun hi => h ⟨i,hi⟩)
    have hNorm := euclidean_norm_le_sqrt_card_of_component_bound
      (smoothTangentDatumField f (Fin.last m) P) (2*κ*amp) (by positivity) hAll
    have he : Real.sqrt ((m+1 : ℕ) : ℝ)*(2*κ*amp)=a*amp/2 := by
      dsimp [κ,s]
      field_simp [hs.ne'] <;> ring
    rw [he] at hNorm
    nlinarith only [hLarge,hNorm,mul_pos ha hamp]
  obtain ⟨i,hi⟩ := hOneLarge
  have hin : i≠Fin.last m := by
    intro he
    subst i
    simp only [smoothTangentDatumField,PiLp.toLp_apply,ite_true,abs_zero] at hi
    have hh : 0<2*κ*amp := by positivity
    linarith only [hi,hh]
  have hLargeI : 2*κ*amp < |PDE.partialDeriv i f P| := by
    simpa only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hin] using hi
  let Q := joinTangentialNormal ((splitTangentialNormal (E x)).1,0)
  have hDiffQ : |PDE.partialDeriv i f Q-PDE.partialDeriv i f P|≤Cf*r :=
    (hDiff P hP i Q (hNear.trans hr1)).trans
      (mul_le_mul_of_nonneg_left hNear hCf.le)
  have hLower : κ*amp≤|PDE.partialDeriv i f Q| := by
    have hh : |PDE.partialDeriv i f P|≤Cf*r+|PDE.partialDeriv i f Q| := by
      calc
        _ = |(PDE.partialDeriv i f P-PDE.partialDeriv i f Q)+PDE.partialDeriv i f Q| := by
          congr 1
          ring
        _ ≤ |PDE.partialDeriv i f P-PDE.partialDeriv i f Q|+
          |PDE.partialDeriv i f Q| := abs_add_le _ _
        _ ≤ _ := by
          have hd : |PDE.partialDeriv i f P-PDE.partialDeriv i f Q|≤Cf*r := by
            rw [abs_sub_comm]
            exact hDiffQ
          linarith only [hd]
    linarith only [hLargeI,hCRκ,hh]
  have hPhysical : |PDE.partialDeriv i f Q|≤‖fderiv ℝ F x‖*B :=
    actual_projected_scalar_tangent_derivative_le_norm E
      (hE.of_le (by simp)) (hEi.of_le (by simp)) f F (hf.of_le (by simp))
      x (hKsource hx) hF i hin B (hInvBound x hx)
  have hh : (κ*amp)/B≤‖fderiv ℝ F x‖ :=
    (div_le_iff₀ hB).mpr (hLower.trans hPhysical)
  calc
    κ/B*amp = (κ*amp)/B := by ring
    _ ≤ ‖fderiv ℝ F x‖ := hh

end WeightedCalderon.CriticalRegularity
