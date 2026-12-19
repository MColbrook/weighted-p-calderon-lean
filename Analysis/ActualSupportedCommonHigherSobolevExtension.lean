module
public import ActualCommonHigherSobolevExtension
public import PDE.Spaces.Sobolev.Extension.HigherOrder.Cutoff
public import PDE.DistributionTheory.TestFunction.CompactCutoff
/-! ONE genuine compact plateau cutoff preserves the SAME L2 extension action
and every full H^j restriction identity while giving ONE fixed compact support
before all states. This is the fixed bounded support clause at manuscript 694.
The native cutoff/weak-Leibniz and compact-bump proofs are the pinned PDEAtlas
Team's Apache-2.0 proofs; the common source extension is independently reviewed.
Codex AI. Accepted parent sources remain unchanged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem exists_actual_smooth_domain_supported_common_Sobolev_extension
    {d : ℕ} (D : SmoothBoundedDomain (d+1)) (M : ℕ)
    (O : Set (Space (d+1))) (hO : IsOpen O)
    (hDO : closure (D.carrier : Set (Space (d+1))) ⊆ O) :
    ∃ K : Set (Space (d+1)), IsCompact K ∧ K ⊆ O ∧
    ∃ (T0 : DerivLp (d+1) 2 D.carrier →L[ℝ] DerivLp (d+1) 2 univ)
      (E : (j : Fin (M+1)) →
        WkpSpaceOn (d+1) j.val 2 D.carrier →L[ℝ] WkpSpaceOn (d+1) j.val 2 univ),
      (restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1))))).comp T0 =
        ContinuousLinearMap.id ℝ (DerivLp (d+1) 2 D.carrier) ∧
      (∀ j,wkpBaseCoordinateCLM.comp (E j) = T0.comp wkpBaseCoordinateCLM) ∧
      (∀ j,(SobolevSpace.GraphSpace.restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (d+1))))).comp (E j) =
          ContinuousLinearMap.id ℝ (WkpSpaceOn (d+1) j.val 2 D.carrier)) ∧
      (∀ u,∀ᵐ x ∂SobolevSpace.domainMeasure (d+1) univ,
        x ∉ K → T0 u x=0) ∧
      (∀ j U,∀ᵐ x ∂SobolevSpace.domainMeasure (d+1) univ,
        x ∉ K → wkpBaseCoordinateCLM (E j U) x=0) := by
  classical
  obtain ⟨T,E,hT,hBase,_⟩ :=
    exists_actual_smooth_domain_common_Sobolev_extension D M
  obtain ⟨ψ,hψ,hOne,_⟩ := _root_.TestFunction.exists_eq_one_on_compact
    hO D.bounded.isCompact_closure hDO
  let C0 : DerivLp (d+1) 2 univ →L[ℝ] DerivLp (d+1) 2 univ :=
    cutoffExtendLp (T := univ) isOpen_univ.measurableSet ψ
  let T0 := C0.comp T
  let E0 := fun j : Fin (M+1) ↦
    (SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM
      (k := j.val) (p := (2 : ℝ≥0∞)) isOpen_univ isOpen_univ
      (Subset.rfl) ψ (subset_univ _)).comp (E j)
  have hCut (u : DerivLp (d+1) 2 D.carrier) :
      (T0 u : Space (d+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (d+1) univ]
        fun x ↦ ψ.toFun x*T u x :=
    cutoffExtendLp_apply_ae isOpen_univ.measurableSet isOpen_univ.measurableSet
      ψ (fun _ _ ↦ trivial) (T u)
  have hT0 :
      (restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1))))).comp T0 =
        ContinuousLinearMap.id ℝ (DerivLp (d+1) 2 D.carrier) := by
    apply ContinuousLinearMap.ext
    intro u
    change restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1)))) (T0 u)=u
    apply Lp.ext
    have hold := restrictDerivLp_apply_ae
      (subset_univ (D.carrier : Set (Space (d+1)))) (T u)
    have ht := DFunLike.congr_fun hT u
    change restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1)))) (T u)=u at ht
    rw [ht] at hold
    have hcutD := (hCut u).filter_mono
      (ae_mono (Measure.restrict_mono
        (subset_univ (D.carrier : Set (Space (d+1)))) le_rfl))
    filter_upwards [restrictDerivLp_apply_ae
      (subset_univ (D.carrier : Set (Space (d+1)))) (T0 u),
      hcutD,hold,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hn hc ho hx
    calc
      _ = T0 u x := hn
      _ = ψ.toFun x*T u x := hc
      _ = T u x := by rw [hOne x (subset_closure hx),one_mul]
      _ = u x := ho.symm
  have hBase0 (j : Fin (M+1)) :
      wkpBaseCoordinateCLM.comp (E0 j) = T0.comp wkpBaseCoordinateCLM := by
    apply ContinuousLinearMap.ext
    intro U
    change wkpBaseCoordinateCLM
      (SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM
        isOpen_univ isOpen_univ (Subset.rfl) ψ (subset_univ _) (E j U)) =
      C0 (T (wkpBaseCoordinateCLM U))
    rw [SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM_base]
    exact congrArg C0 (DFunLike.congr_fun (hBase j) U)
  have hGraph (j : Fin (M+1)) :
      (SobolevSpace.GraphSpace.restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (d+1))))).comp (E0 j) =
          ContinuousLinearMap.id ℝ (WkpSpaceOn (d+1) j.val 2 D.carrier) := by
    apply ContinuousLinearMap.ext
    intro U
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    have hb := DFunLike.congr_fun (hBase0 j) U
    simp only [ContinuousLinearMap.comp_apply] at hb
    change restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1))))
      (wkpBaseCoordinateCLM (E0 j U)) = wkpBaseCoordinateCLM U
    rw [hb]
    exact DFunLike.congr_fun hT0 (wkpBaseCoordinateCLM U)
  have hSupport (u : DerivLp (d+1) 2 D.carrier) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (d+1) univ,
        x ∉ tsupport ψ.toFun → T0 u x=0 := by
    filter_upwards [hCut u] with x hx hn
    rw [hx,image_eq_zero_of_notMem_tsupport hn,zero_mul]
  refine ⟨tsupport ψ.toFun,ψ.hasCompactSupport,hψ,T0,E0,hT0,hBase0,hGraph,hSupport,?_⟩
  intro j U
  have hb := DFunLike.congr_fun (hBase0 j) U
  simp only [ContinuousLinearMap.comp_apply] at hb
  rw [hb]
  exact hSupport (wkpBaseCoordinateCLM U)
end WeightedCalderon.Friedrichs
