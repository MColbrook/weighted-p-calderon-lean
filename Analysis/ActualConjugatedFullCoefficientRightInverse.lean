module

public import ActualConjugatedInverseData
public import UniformConjugatedEstimate

/-!
# Actual full coefficient witnesses of the conjugated right inverse

New retained-witness integration by Codex AI.
The accepted original analytic proof is reused with its attribution below.
This retains the manuscript order of choices: finite approximation and
bounded coordinate domains, then Kc, then h0. The same real L2 operator
has the exact C0/(h sqrt Kc) bound and the actual local H_h^(s+2) estimate
for every local H_h^s forcing graph, with h0 fixed before the order s.
No boundary condition or regularity certificate for the unknown is assumed.
Author: Codex AI; model coercivity and Hilbert duality
by Codex AI; coefficient construction by the analytic-review agent;
Mathlib/PDEAtlas analytic reuse is Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))} {V : Set (Space (n + 2))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3000000 in
theorem exists_actual_conjugated_full_coefficient_right_inverse (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hbounded : Bornology.IsBounded (Ω : Set (Space (n + 2))))
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ (Ω : Set (Space (n + 2)))) :
    ∃ (W : UniformEllipticFamily (n+2)) (Kc C0 : ℝ)
      (R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω)),
      1≤Kc ∧ 0<C0 ∧ W.radius<C.radius ∧
      C0=2*modelH2EstimateConstant (n+2) p (modelEllipticityLower p) (modelEllipticityUpper p) ∧
      (∀ h : ℝ,∀ hh : 0<h,∀ hh0 : h≤W.radius,
        let s : SmallParameter W.radius := ⟨h,hh,hh0⟩
        ‖R h‖≤C0/(h*Real.sqrt Kc) ∧
        (∀ hs : |h|<C.radius,∀ φ : SmoothTest Ω,∀ y∈Ω,
          actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs φ y=
            familyTestOperator W s φ y) ∧
        ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
          (∫ y,R h f y*
            (exponentialConjugation (quadraticPhase Kc (0 : Fin (n+2)))
              (quadraticPhase_contDiff Kc 0) (familyTestAdjoint W s) φ) y
              ∂volume.restrict (Ω : Set (Space (n+2))))=
            ∫ y,f y*φ y ∂volume.restrict (Ω : Set (Space (n+2)))) ∧
      ∀ k : ℕ,∃ Cs : ℝ,0<Cs ∧
        ∀ h : ℝ,∀ hh : 0<h,h≤W.radius →
        ∀ F : WkpSpaceOn (n+2) k 2 (Ω : Set (Space (n+2))),
        ∃ U : WkpSpaceOn (n+2) (k+2) 2 V,
          baseRepresentative U=ᵐ[SobolevSpace.domainMeasure (n+2) V]
            (R h (wkpBaseCoordinateCLM F) : Space (n+2) → ℝ) ∧
          localScaledHilbertNorm h U≤Cs/h*localScaledHilbertNorm h F := by
  let K := closure (Ω : Set (Space (n + 2)))
  have hK : IsCompact K := hbounded.isCompact_closure
  obtain ⟨χ, hχsupport, hχone, -, hχrange⟩ := TestFunction.exists_eq_one_on_compact isOpen_univ hK (subset_univ K)
  have hχΩ : ∀ x ∈ Ω, χ.toFun x = 1 := fun x hx ↦ hχone x (subset_closure hx)
  obtain ⟨q, W, Kc, C0, R, hKc, hC0, hWR, hCeq, hData⟩ :=
    exists_actual_conjugated_inverse_data p hp ell theta C v hv hvp M c χ.toFun hc χ.contDiff χ.hasCompactSupport
      (fun x ↦ (hχrange x).1) hχΩ K hK subset_closure
  refine ⟨W,Kc,C0,R,hKc,hC0,hWR,hCeq,?_,?_⟩
  · intro h hh hh0
    let s : SmallParameter W.radius := ⟨h,hh,hh0⟩
    dsimp only
    refine ⟨(hData s).1,?_,?_⟩
    · intro hs φ y hy
      exact ((hData s).2.1 hs φ y hy).trans (((hData s).2.2.1 φ y hy).symm)
    · intro f φ
      have hAdj : familyTestAdjoint (Ω := Ω) W s =
          perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) (q h) := by
        apply LinearMap.ext
        intro ψ
        exact familyTestAdjoint_eq_of_actual_operator W s
          (perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) (q h))
          (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) (q h))
          ((hData s).2.2.1)
          (perturbedProductModel_pairing_adjoint p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) (q h)) ψ
      rw [hAdj]
      exact (hData s).2.2.2 f φ

  · intro k
    let Psi := quadraticPhase Kc (0 : Fin (n + 2))
    have hPsi : ContDiff ℝ ∞ Psi := quadraticPhase_contDiff Kc 0
    obtain ⟨CL, hCL, hreg⟩ := uniformFamily_conjugated_local_estimate W
      (Approximation.standardMollifier (n + 2)) k hV hVc hVΩ Psi hPsi χ hχΩ
    have hKpos : 0 < Kc := zero_lt_one.trans_le hKc
    have hsqrt : 0 < Real.sqrt Kc := Real.sqrt_pos.mpr hKpos
    let CI := C0 / Real.sqrt Kc
    have hCI : 0 ≤ CI := (div_pos hC0 hsqrt).le
    let Cs := CL * (1 + CI) + 1
    have hCs : 0 < Cs := by
      have hp := mul_nonneg hCL (by linarith : 0 ≤ 1 + CI)
      dsimp only [Cs]
      linarith
    refine ⟨Cs, hCs, ?_⟩
    intro h hh hh0 F
    let s : SmallParameter W.radius := ⟨h, hh, hh0⟩
    have hAdj : familyTestAdjoint (Ω := Ω) W s =
        perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) (q h) := by
      apply LinearMap.ext
      intro φ
      exact familyTestAdjoint_eq_of_actual_operator W s
        (perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) (q h))
        (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) (q h))
        ((hData s).2.2.1) (perturbedProductModel_pairing_adjoint p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) (q h)) φ
    obtain ⟨U, hU, hUnorm⟩ := hreg s F (R h (wkpBaseCoordinateCLM F)) (by
      intro φ
      rw [hAdj]
      exact (hData s).2.2.2 (wkpBaseCoordinateCLM F) φ)
    have hRN : ‖R h (wkpBaseCoordinateCLM F)‖ ≤ CI / h * localScaledHilbertNorm h F := by
      have hB : ‖R h‖ ≤ CI / h := (hData s).1.trans_eq (by dsimp only [CI]; ring)
      exact ((R h).le_opNorm _).trans (mul_le_mul hB
        (norm_base_le_localScaledHilbertNorm h F) (norm_nonneg _) (div_nonneg hCI hh.le))
    have hcoef : 1 + CI / h ≤ (1 + CI) / h := by
      have hi : 1 ≤ 1 / h := (le_div_iff₀ hh).mpr (by simpa using hh0.trans W.radius_le_one)
      calc
        _ ≤ 1 / h + CI / h := add_le_add hi le_rfl
        _ = _ := by ring
    have hHN : 0 ≤ localScaledHilbertNorm h F := Real.sqrt_nonneg _
    refine ⟨U, hU, ?_⟩
    calc
      _ ≤ CL * (localScaledHilbertNorm h F + CI / h * localScaledHilbertNorm h F) :=
        hUnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hRN) hCL)
      _ = CL * ((1 + CI / h) * localScaledHilbertNorm h F) := by ring
      _ ≤ CL * (((1 + CI) / h) * localScaledHilbertNorm h F) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hHN) hCL
      _ = (CL * (1 + CI)) / h * localScaledHilbertNorm h F := by ring
      _ ≤ Cs / h * localScaledHilbertNorm h F :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp only [Cs]; linarith) hh.le) hHN

end WeightedCalderon.Profile
