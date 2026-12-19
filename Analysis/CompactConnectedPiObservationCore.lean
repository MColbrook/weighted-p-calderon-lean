module
public import CompactConnectedObservationCore
/-! The compact connected-core construction in the actual finite-coordinate
sup-norm model, transported by the genuine PiLp continuous linear equivalence.
Codex AI; no topology or connectedness is postulated. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem exists_compact_connected_pi_core
    {n : ℕ} (U K : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hConn : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (q : Fin n → ℝ) (hq : q ∈ U) :
    ∃ L : Set (Fin n → ℝ), IsCompact L ∧ IsConnected L ∧
      K ⊆ L ∧ q ∈ L ∧ L ⊆ U := by
  let e : Space n ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let Ue := e.symm '' U
  let Ke := e.symm '' K
  have hUe : IsOpen Ue := e.symm.toHomeomorph.isOpenMap U hU
  have hCone : IsConnected Ue := hConn.image e.symm e.symm.continuous.continuousOn
  have hKe : IsCompact Ke := hK.image e.symm.continuous
  have hKeUe : Ke ⊆ Ue := image_mono hKU
  have hqe : e.symm q ∈ Ue := mem_image_of_mem _ hq
  obtain ⟨Le, hLec, hLeconn, hKeLe, hqLe, hLeUe⟩ :=
    exists_compact_connected_core Ue Ke hUe hCone hKe hKeUe (e.symm q) hqe
  refine ⟨e '' Le, hLec.image e.continuous,
    hLeconn.image e e.continuous.continuousOn, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨e.symm x, hKeLe (mem_image_of_mem _ hx), e.apply_symm_apply x⟩
  · exact ⟨e.symm q, hqLe, e.apply_symm_apply q⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hLeUe hy
    simpa only [← hzy, e.apply_symm_apply] using hz
end WeightedCalderon.ObservationGeometry
