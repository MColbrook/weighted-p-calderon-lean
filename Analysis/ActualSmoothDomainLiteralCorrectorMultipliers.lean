module
public import ActualCommonHigherSobolevExtension
public import ActualUniformScaledExponentialConjugation
public import ActualLocalScaledSobolevOperators
/-! Source-only E / eta0 / exp(Psi) operations for a true smaller
smooth domain inside a bounded physical room. SAME actual maps and
all exact Hh bounds precede h. Both full graph restriction and
literal AE multiplication are retained. No extension certificate.
Codex AI; common extension by Native. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_literal_corrector_multipliers
    {d k : ℕ} (D : SmoothBoundedDomain (d+1))
    (O : TopologicalSpace.Opens (Space (d+1)))
    (hOc : IsCompact (closure (O : Set (Space (d+1)))))
    (hDO : closure (D.carrier : Set (Space (d+1))) ⊆ (O : Set (Space (d+1))))
    (Psi : Space (d+1)→ℝ) (hPsi : ContDiff ℝ ∞ Psi) :
    ∃ eta0 : NativeTest (d+1),tsupport eta0.toFun ⊆ (O : Set (Space (d+1))) ∧
      (∀ x∈D.carrier,eta0.toFun x=1) ∧
    ∃ (E : WkpSpaceOn (d+1) (k+2) 2 D.carrier →L[ℝ]
          WkpSpaceOn (d+1) (k+2) 2 O)
      (P M : WkpSpaceOn (d+1) (k+2) 2 O →L[ℝ] WkpSpaceOn (d+1) (k+2) 2 O)
      (S : WkpSpaceOn (d+1) k 2 O →L[ℝ] WkpSpaceOn (d+1) k 2 O) (C : ℝ),
      0<C ∧
      (∀ W,restrictCLM D.carrier.isOpen.measurableSet
        (fun x hx => hDO (subset_closure hx)) (E W)=W) ∧
      (∀ W,baseRepresentative (P W)=ᵐ[SobolevSpace.domainMeasure (d+1) O]
          (fun x => Real.exp (Psi x)*baseRepresentative W x) ∧
        baseRepresentative (M W)=ᵐ[SobolevSpace.domainMeasure (d+1) O]
          (fun x => Real.exp (-Psi x)*baseRepresentative W x)) ∧
      (∀ F,baseRepresentative (S F)=ᵐ[SobolevSpace.domainMeasure (d+1) O]
        (fun x => eta0.toFun x*Real.exp (Psi x)*baseRepresentative F x)) ∧
      (∀ W,P (M W)=W ∧ M (P W)=W) ∧
      ∀ h : ℝ,0 ≤ h → h ≤ 1 →
        (∀ W,localScaledHilbertNorm h (E W) ≤ C*localScaledHilbertNorm h W) ∧
        (∀ W,localScaledHilbertNorm h (M W) ≤ C*localScaledHilbertNorm h W) ∧
        (∀ F,localScaledHilbertNorm h (S F) ≤ C*localScaledHilbertNorm h F) := by
  obtain ⟨eta0,hSupp,hOne,_⟩ :=
    TestFunction.exists_eq_one_on_compact O.isOpen D.bounded.isCompact_closure hDO
  obtain ⟨T0,EE,_hT,hBase,hGraph⟩ :=
    exists_actual_smooth_domain_common_Sobolev_extension D (k+2)
  obtain ⟨CE,hCE,hEBound⟩ :=
    exists_actual_common_Sobolev_uniform_scaled_bound isOpen_univ T0 EE hBase
  let Eg := EE ⟨k+2,Nat.lt_succ_self _⟩
  let E := (restrictCLM O.isOpen.measurableSet (subset_univ
    (O : Set (Space (d+1))))).comp Eg
  have hEg (W : WkpSpaceOn (d+1) (k+2) 2 D.carrier) :
      restrictCLM D.carrier.isOpen.measurableSet (subset_univ _) (Eg W)=W :=
    DFunLike.congr_fun (hGraph ⟨k+2,Nat.lt_succ_self _⟩) W
  have hE (W : WkpSpaceOn (d+1) (k+2) 2 D.carrier) :
      restrictCLM D.carrier.isOpen.measurableSet
        (fun x hx => hDO (subset_closure hx)) (E W)=W := by
    apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
    have hO : baseRepresentative (E W)=ᵐ[SobolevSpace.domainMeasure (d+1) O]
        baseRepresentative (Eg W) :=
      restrictDerivLp_apply_ae (subset_univ (O : Set (Space (d+1))))
        (wkpBaseCoordinateCLM (Eg W))
    have hOD := hO.filter_mono (ae_mono (Measure.restrict_mono
      (fun x hx => hDO (subset_closure hx)) le_rfl))
    have hD : baseRepresentative W=ᵐ[SobolevSpace.domainMeasure (d+1) D.carrier]
        baseRepresentative (Eg W) := by
      have ha := restrictDerivLp_apply_ae (subset_univ (D.carrier : Set (Space (d+1))))
        (wkpBaseCoordinateCLM (Eg W))
      have heq := congrArg wkpBaseCoordinateCLM (hEg W)
      change restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1))))
        (wkpBaseCoordinateCLM (Eg W))=wkpBaseCoordinateCLM W at heq
      rw [heq] at ha
      exact ha
    have hr := restrictDerivLp_apply_ae
      (fun x hx => hDO (subset_closure hx)) (wkpBaseCoordinateCLM (E W))
    exact hr.trans (hOD.trans hD.symm)
  obtain ⟨P,M,CM,hCM,hPMRead,hInv,hPMBound⟩ :=
    exists_actual_uniform_scaled_exponential_conjugation
      (m:=k+2) (O : Set (Space (d+1))) O.isOpen hOc Psi hPsi
  obtain ⟨P0,_M0,CP,hCP,hPRead,_hPInv,hPBound⟩ :=
    exists_actual_uniform_scaled_exponential_conjugation
      (m:=k) (O : Set (Space (d+1))) O.isOpen hOc Psi hPsi
  let A := actual_order_cutoffCLM (O : Set (Space (d+1))) O.isOpen eta0 k
  let S := A.comp P0
  obtain ⟨CA,hCA,hABound⟩ :=
    exists_actual_uniform_scaled_cutoff_multiplier_bound (m:=k)
      (O : Set (Space (d+1))) O.isOpen eta0
  let C := max CE (max CM (CA*CP))
  have hC : 0<C := lt_of_lt_of_le hCE (le_max_left _ _)
  refine ⟨eta0,hSupp,(fun x hx => hOne x (subset_closure hx)),E,P,M,S,C,hC,hE,
    hPMRead,?_,hInv,?_⟩
  · intro F
    filter_upwards [actual_order_cutoffCLM_base_ae
      (O : Set (Space (d+1))) O.isOpen eta0 (P0 F),(hPRead F).1] with x hx hy
    change baseRepresentative (S F) x=_ at hx ⊢
    rw [hx,hy]
    ring
  · intro h hh hh1
    refine ⟨?_,?_,?_⟩
    · intro W
      have hBound := (actual_local_scaled_Hilbert_restrict_le O.isOpen.measurableSet
        (subset_univ (O : Set (Space (d+1)))) hh (Eg W)).trans (hEBound h hh hh1 W)
      exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · intro W
      exact ((hPMBound h hh hh1 W).2).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (Real.sqrt_nonneg _))
    · intro F
      have hb := (hABound h hh hh1 (P0 F)).trans
        (mul_le_mul_of_nonneg_left (hPBound h hh hh1 F).1 hCA.le)
      have hc : CA*CP ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      exact (hb.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

end WeightedCalderon.Friedrichs
end
