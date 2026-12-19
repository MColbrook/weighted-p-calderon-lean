module
public import CompactPhysicalPlaneH1

/-! Actual compact plane families lift into the closed Banach space of genuine
value/first-derivative jets with polynomial frequency norm. Outside the true
amplitude support every derivative is zero by a real equality germ. This permits
Bochner integration with bounded point evaluations before passing to H1.
Codex AI; actual closed coefficient construction and
attributed compact jet calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonN.BallDirichlet
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open scoped ContDiff BoundedContinuousFunction InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ} [NeZero d]

theorem exists_actual_compact_plane_closed_first_jets
    (b : Space d → ℂ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (r : Space d → X n) (hr : ContDiff ℝ ∞ r)
    (L : ℂ →L[ℝ] ℝ) :
    ∃ J : X n → ClosedCoefficientJets d 1,
      ContDiff ℝ ∞ J ∧
      (∀ ξ (j : Fin 2) x,(J ξ).val j x=
        iteratedFDeriv ℝ j.val (fun z => L (b z*Complex.exp (Complex.I*(⟪ξ,r z⟫_ℝ : ℂ)))) x) ∧
      ∃ C : ℝ,0≤C ∧ ∀ ξ,‖J ξ‖≤C*(1+‖ξ‖) := by
  let f := fun q : X n × Space d => L (b q.2*Complex.exp (Complex.I*(⟪q.1,r q.2⟫_ℝ : ℂ)))
  have hf : ContDiff ℝ ∞ f :=
    L.contDiff.comp ((hb.comp contDiff_snd).mul
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.inner ℝ (hr.comp contDiff_snd)))).cexp)
  let K := tsupport b
  have hK : IsCompact K := hbc
  have hSupp : ∀ ξ x,x∉K → f (ξ,x)=0 := by
    intro ξ x hx
    simp only [f,image_eq_zero_of_notMem_tsupport hx,zero_mul,map_zero]
  let J := commonSupportClosedCoefficientFamily 1 f hf K hK hSupp
  refine ⟨J,contDiff_commonSupportClosedCoefficientFamily 1 f hf K hK hSupp,
    fun ξ j x => rfl,?_⟩
  obtain ⟨B,hB,hJets⟩ := exists_compact_physical_plane_first_jet_bound hK b hb r hr
  refine ⟨‖L‖*B,by positivity,?_⟩
  intro ξ
  change ‖(J ξ).val‖≤(‖L‖*B)*(1+‖ξ‖)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖iteratedFDeriv ℝ j.val (fun z => f (ξ,z)) x‖≤_
  by_cases hx : x∈K
  · let g := fun z => b z*Complex.exp (Complex.I*(⟪ξ,r z⟫_ℝ : ℂ))
    have hg : ContDiff ℝ ∞ g := hb.mul
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
        ((innerSL ℝ ξ).contDiff.comp hr))).cexp
    exact (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp : (j.val:ℕ∞ω)≤∞)).trans
      ((mul_le_mul_of_nonneg_left (hJets ξ x hx j.val (by omega)) (norm_nonneg L)).trans_eq (by ring))
  · have hz : iteratedFDeriv ℝ j.val (fun z => f (ξ,z)) x=0 := by
      by_contra h
      have hSup := support_iteratedFDeriv_subset j.val h
      have hKsup : tsupport (fun z => f (ξ,z))⊆K :=
        closure_minimal (fun z hz => by by_contra h;exact hz (hSupp ξ z h)) hK.isClosed
      exact hx (hKsup hSup)
    rw [hz,norm_zero]
    positivity

end WeightedCalderon.GreenSource
