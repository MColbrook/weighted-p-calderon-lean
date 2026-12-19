module
public import FirstTransport
public import PDE.FDeriv.PartialDeriv
/-! The manuscript's phase-zero obstruction (display D069).
Actual C2 coordinate derivatives commute by the pinned PDEAtlas/Mathlib
Schwarz theorem. The unequal ORIGINAL first transport constants therefore
force the displayed mixed logarithmic-weight derivative to vanish.
No compatibility or mixed-derivative certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem actual_first_transport_phase_zero_obstruction
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (p : ℝ) (hp : 1<p) (a c : Fin n)
    (ell b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hell : ContDiffOn ℝ 2 ell U) (hb : ContDiffOn ℝ 2 b U)
    (hFirst : ∀ x∈U, PDE.partialDeriv a ell x=
      (-(p+2)/(4*p*(p-1)))*PDE.partialDeriv a b x)
    (hSecond : ∀ x∈U, PDE.partialDeriv c ell x=
      (-(3*p-2)/(4*p*(p-1)))*PDE.partialDeriv c b x) :
    ∀ x∈U, ((2-p)/(2*p*(p-1)))*
      PDE.partialDeriv a (PDE.partialDeriv c b) x=0 := by
  intro x hx
  let c1 : ℝ := -(p+2)/(4*p*(p-1))
  let c2 : ℝ := -(3*p-2)/(4*p*(p-1))
  have firstGerm : PDE.partialDeriv a ell =ᶠ[𝓝 x]
      (fun y => c1*PDE.partialDeriv a b y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hFirst y hy
  have secondGerm : PDE.partialDeriv c ell =ᶠ[𝓝 x]
      (fun y => c2*PDE.partialDeriv c b y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hSecond y hy
  have hD1 : PDE.partialDeriv c (PDE.partialDeriv a ell) x=
      c1*PDE.partialDeriv c (PDE.partialDeriv a b) x := by
    exact (PDE.partialDeriv_eq_of_fderiv_eq firstGerm.fderiv_eq c).trans
      (by simpa only [smul_eq_mul] using
        (PDE.partialDeriv_const_smul c1
          (i := c) (f := PDE.partialDeriv a b) (x := x)))
  have hD2 : PDE.partialDeriv a (PDE.partialDeriv c ell) x=
      c2*PDE.partialDeriv a (PDE.partialDeriv c b) x := by
    exact (PDE.partialDeriv_eq_of_fderiv_eq secondGerm.fderiv_eq a).trans
      (by simpa only [smul_eq_mul] using
        (PDE.partialDeriv_const_smul c2
          (i := a) (f := PDE.partialDeriv c b) (x := x)))
  have hCommEll := PDE.partialDeriv_partialDeriv_comm_at c a
    ((hell x hx).contDiffAt (hU.mem_nhds hx))
  have hCommB := PDE.partialDeriv_partialDeriv_comm_at c a
    ((hb x hx).contDiffAt (hU.mem_nhds hx))
  rw [hCommB] at hD1
  have hConstants : (2-p)/(2*p*(p-1))=c2-c1 := by
    dsimp [c1,c2]
    have hp0 : p≠0 := by linarith
    have hpm : p-1≠0 := by linarith
    field_simp [hp0,hpm]
    <;> ring
  rw [hConstants]
  nlinarith [hD1,hD2,hCommEll]

theorem actual_first_transport_phase_zero_mixed_log_weight_vanishes
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (p : ℝ) (hp : 1<p) (hp2 : p≠2) (a c : Fin n)
    (ell b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hell : ContDiffOn ℝ 2 ell U) (hb : ContDiffOn ℝ 2 b U)
    (hFirst : ∀ x∈U, PDE.partialDeriv a ell x=
      (-(p+2)/(4*p*(p-1)))*PDE.partialDeriv a b x)
    (hSecond : ∀ x∈U, PDE.partialDeriv c ell x=
      (-(3*p-2)/(4*p*(p-1)))*PDE.partialDeriv c b x) :
    ∀ x∈U,PDE.partialDeriv a (PDE.partialDeriv c b) x=0 := by
  intro x hx
  have h := actual_first_transport_phase_zero_obstruction
    U hU p hp a c ell b hell hb hFirst hSecond x hx
  have hc : (2-p)/(2*p*(p-1))≠0 :=
    div_ne_zero (by intro hz; apply hp2; linarith)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith))
  exact (mul_eq_zero.mp h).resolve_left hc

end WeightedCalderon.Profile
end
