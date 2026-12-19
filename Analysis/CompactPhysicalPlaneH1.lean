module
public import CompactPhysicalPlaneFirstJets
public import DomainRestrictedForcingJets

/-! The actual compact plane family has polynomial norm in the genuine native
H1 graph. The graph is constructed from its actual spatial derivatives, with
ONE constant before all frequencies. This makes Schwartz-weighted plane lifts
Bochner integrable and permits continuous weak-DN evaluation after integration.
Codex AI; pinned genuine Sobolev graph/closed coefficient
lift and actual compact plane jets are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff Sobolev ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ} [NeZero d]

theorem exists_actual_compact_plane_H1_family
    (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (SobolevSpace.domainMeasure d Ω)]
    (b : Space d → ℂ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (r : Space d → X n) (hr : ContDiff ℝ ∞ r)
    (J : Set (Space d)) (hJ : IsCompact J) (hΩJ : Ω⊆J)
    (L : ℂ →L[ℝ] ℝ) :
    ∃ W : X n → WkpSpaceOn d 1 2 Ω,
      ContDiff ℝ ∞ W ∧
      (∀ ξ a,(wkpCoordinateCLM a (W ξ) : Space d → ℝ)
        =ᵐ[SobolevSpace.domainMeasure d Ω]
          PDE.iteratedPartialDeriv a.toList (fun x => L (b x*Complex.exp (Complex.I*(⟪ξ,r x⟫_ℝ : ℂ))))) ∧
      ∃ C : ℝ,0≤C ∧ ∀ ξ,‖W ξ‖≤C*(1+‖ξ‖) := by
  let f := fun q : X n × Space d => L (b q.2*Complex.exp (Complex.I*(⟪q.1,r q.2⟫_ℝ : ℂ)))
  have hf : ContDiff ℝ ∞ f := by
    apply L.contDiff.comp
    exact (hb.comp contDiff_snd).mul
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.inner ℝ (hr.comp contDiff_snd)))).cexp
  let K := tsupport b
  have hK : IsCompact K := hbc
  have hSupp : ∀ ξ x,x∉K → f (ξ,x)=0 := by
    intro ξ x hx
    simp only [f,image_eq_zero_of_notMem_tsupport hx,zero_mul,map_zero]
  let W := domainSobolevForcingFamily Ω 1 f hf K hK hSupp
  refine ⟨W,domainSobolevForcingFamily_contDiff Ω 1 f hf K hK hSupp,
    fun ξ a => domainSobolevForcingFamily_coordinate_ae Ω 1 f hf K hK hSupp ξ a,?_⟩
  obtain ⟨C0,hC0,hSob⟩ := domainSobolevForcingFamily_all_parameter_jets_on_domain
    (P := X n) Ω hΩ 1
  obtain ⟨B,hB,hJets⟩ := exists_compact_physical_plane_first_jet_bound hJ b hb r hr
  refine ⟨C0*(‖L‖*B),by positivity,?_⟩
  intro ξ
  have hBound : ∀ j≤0,∀ l≤1,∀ x∈Ω,
      ‖iteratedFDeriv ℝ j (fun ν : X n => iteratedFDeriv ℝ l (fun z => f (ν,z)) x) ξ‖≤
        (‖L‖*B)*(1+‖ξ‖) := by
    intro j hj l hl x hx
    have hj0 : j=0 := by omega
    subst j
    rw [norm_iteratedFDeriv_zero]
    let g := fun z => b z*Complex.exp (Complex.I*(⟪ξ,r z⟫_ℝ : ℂ))
    have hg : ContDiff ℝ ∞ g := hb.mul
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
        ((innerSL ℝ ξ).contDiff.comp hr))).cexp
    exact (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp : (l:ℕ∞ω)≤(∞:ℕ∞ω))).trans
      ((mul_le_mul_of_nonneg_left (hJets ξ x (hΩJ hx) l hl) (norm_nonneg L)).trans_eq (by ring))
  have h := hSob f hf K hK hSupp ξ 0 ((‖L‖*B)*(1+‖ξ‖)) (by positivity) hBound 0 le_rfl
  simpa only [norm_iteratedFDeriv_zero,mul_assoc] using h

end WeightedCalderon.GreenSource
