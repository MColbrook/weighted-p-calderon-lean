module

public import LocalC1TestPairing
public import NormalizedFluxLocality
public import PDE.FDeriv.Calculus

/-!
# The normalized classical divergence equals the actual weak flux pairing

Only C¹ regularity on the open test domain is needed. The proof reuses the
proved local scalar integration-by-parts identities, with actual compact
quotient tests, actual Fréchet coordinate divergence and genuine Lebesgue
integrals. No regularity outside the test domain is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem local_classical_shiftedFlux_pairing (p h : ℝ) (a : Fin n)
    (F : Space n → Space n) (hF : ContDiffOn ℝ 1 F (Ω : Set (Space n))) (ψ : SmoothTest Ω) :
    (∫ x : Space n, -⟪F x, h • gradient (ψ : Space n → ℝ) x -
      ((p - 1) * ψ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ) =
        ∫ x : Space n, (h * euclideanDivergence F x + (p - 1) * F x a) * ψ x := by
  let Fi (i : Fin n) : Space n → ℝ := fun x => F x i
  have hFi (i : Fin n) (x : Space n) (hx : x ∈ Ω) : ContDiffAt ℝ 1 (Fi i) x := by
    have hp : ContDiffAt ℝ 1 (waveCoordinate i) (F x) := (waveCoordinate i).contDiff.contDiffAt
    simpa only [Fi, Function.comp_def, waveCoordinate_apply] using! hp.comp x (hF.contDiffAt (Ω.isOpen.mem_nhds hx))
  have hFic (i : Fin n) : ContinuousOn (Fi i) (Ω : Set (Space n)) :=
    fun x hx => (hFi i x hx).continuousAt.continuousWithinAt
  have hDic (i : Fin n) : ContinuousOn (coordinateDerivative i (Fi i)) (Ω : Set (Space n)) := by
    intro x hx
    have hd := PDE.contDiffAt_partialDeriv 0 (hFi i x hx) i
    have hdC : ContinuousWithinAt (PDE.partialDeriv i (Fi i)) (Ω : Set (Space n)) x :=
      hd.continuousAt.continuousWithinAt
    change ContinuousWithinAt (fun y => fderiv ℝ (Fi i) y (EuclideanSpace.basisFun (Fin n) ℝ i)) (Ω : Set (Space n)) x
    simpa only [PDE.partialDeriv, EuclideanSpace.basisFun_apply] using! hdC
  let V (i : Fin n) : SmoothTest Ω :=
    (-h) • derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ + (if i = a then p - 1 else 0) • ψ
  have hpoint (x : Space n) :
      -⟪F x, h • gradient (ψ : Space n → ℝ) x -
        ((p - 1) * ψ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ =
          ∑ i : Fin n, Fi i x * V i x := by
    have hid := normalizedFlux_quotient_test_identity p h a (fun _ : Space n => (1 : ℝ))
      (ψ : Space n → ℝ) contDiff_const ψ.contDiff x (F x) one_ne_zero
    have hDzero (i : Fin n) (y : Space n) : coordinateDerivative i (fun _ : Space n => (1 : ℝ)) y = 0 := by
      unfold coordinateDerivative
      have hd : HasFDerivAt (fun _ : Space n => (1 : ℝ)) (0 : Space n →L[ℝ] ℝ) y :=
        hasFDerivAt_const (1 : ℝ) y
      rw [hd.fderiv]
      rfl
    simp only [one_smul, div_one, normalizedWeakDrift, hDzero, mul_zero, zero_add] at hid
    simpa only [coordinateDerivative, Fi, V, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivative_apply] using! hid
  have hterms (i : Fin n) : Integrable (fun x : Space n => Fi i x * V i x) volume :=
    functionPairing_integrable_on_domain (Fi i) (hFic i) (V i)
  have hdterms (i : Fin n) : Integrable (fun x : Space n => coordinateDerivative i (Fi i) x * ψ x) volume :=
    functionPairing_integrable_on_domain _ (hDic i) ψ
  have hbase : Integrable (fun x : Space n => F x a * ψ x) volume :=
    functionPairing_integrable_on_domain (Fi a) (hFic a) ψ
  have hterm (i : Fin n) : functionPairing (Fi i) (V i) =
      h * (∫ x : Space n, coordinateDerivative i (Fi i) x * ψ x) +
        (if i = a then p - 1 else 0) * functionPairing (Fi i) ψ := by
    have hL := functionPairing_integrable_on_domain (Fi i) (hFic i)
      ((-h) • derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ)
    have hR := functionPairing_integrable_on_domain (Fi i) (hFic i) ((if i = a then p - 1 else 0) • ψ)
    have hsum : functionPairing (Fi i) (V i) =
        functionPairing (Fi i) ((-h) • derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ) +
        functionPairing (Fi i) ((if i = a then p - 1 else 0) • ψ) := by
      unfold functionPairing V
      change (∫ x : Space n, Fi i x * ((-h) * derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ x +
        (if i = a then p - 1 else 0) * ψ x)) = _
      simp only [mul_add]
      exact integral_add hL hR
    rw [hsum, functionPairing_smul_right, functionPairing_smul_right,
      localC1_functionPairing_derivative i (Fi i) (hFi i) ψ]
    ring
  have hright : (∫ x : Space n, (h * euclideanDivergence F x + (p - 1) * F x a) * ψ x) =
      h * (∑ i : Fin n, ∫ x : Space n, coordinateDerivative i (Fi i) x * ψ x) +
        (p - 1) * functionPairing (Fi a) ψ := by
    have hfun : (fun x : Space n => (h * euclideanDivergence F x + (p - 1) * F x a) * ψ x) =
        fun x => h * (∑ i : Fin n, coordinateDerivative i (Fi i) x * ψ x) +
          (p - 1) * (Fi a x * ψ x) := by
      funext x
      unfold euclideanDivergence coordinateDerivative Fi
      rw [← Finset.sum_mul]
      ring
    rw [hfun, integral_add ((integrable_finsetSum _ (fun i _ => hdterms i)).const_mul h)
      (hbase.const_mul (p - 1)), integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => hdterms i)]
    rfl
  calc
    (∫ x : Space n, -⟪F x, h • gradient (ψ : Space n → ℝ) x -
      ((p - 1) * ψ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ) =
        ∫ x : Space n, ∑ i : Fin n, Fi i x * V i x :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∑ i : Fin n, functionPairing (Fi i) (V i) := integral_finsetSum _ (fun i _ => hterms i)
    _ = _ := by
      simp_rw [hterm]
      rw [hright]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem local_classical_normalizedFlux_pairing (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (F : Space n → Space n) (hF : ContDiffOn ℝ 1 F (Ω : Set (Space n))) (φ : SmoothTest Ω) :
    (∫ x : Space n, normalizedVectorFluxTestIntegrand p h a q F φ x) =
      ∫ x : Space n, ((q x)⁻¹ * (h * euclideanDivergence F x + (p - 1) * F x a)) * φ x := by
  have hqi : ContDiff ℝ ∞ (fun x => (q x)⁻¹) := hq.inv hqn
  let ψ : SmoothTest Ω := multiplier (fun x => (q x)⁻¹) hqi φ
  have hψfun : (ψ : Space n → ℝ) = fun x => φ x / q x := by
    funext x
    simp only [ψ, multiplier_apply, div_eq_mul_inv]
    ring
  have hψvalue (x : Space n) : ψ x = φ x / q x := congrFun hψfun x
  have hfun : normalizedVectorFluxTestIntegrand p h a q F φ =
      fun x => -⟪F x, h • gradient (ψ : Space n → ℝ) x -
        ((p - 1) * ψ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ := by
    funext x
    unfold normalizedVectorFluxTestIntegrand
    rw [← hψfun, ← hψvalue]
  rw [hfun, local_classical_shiftedFlux_pairing p h a F hF ψ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (h * euclideanDivergence F x + (p - 1) * F x a) * ψ x =
      ((q x)⁻¹ * (h * euclideanDivergence F x + (p - 1) * F x a)) * φ x
    rw [hψvalue]
    ring

end WeightedCalderon.CompactTest
