module
public import NativeMetricGreenDifferenceFubini
/-! Actual smooth annular representation of two-domain native source differences.
All PDE, support, commutator, integrability and Fubini steps are derived.
Full native distribution identification still requires tensor-test density.
Codex AI, reusing the attributed predecessor proofs. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter CalderonN
open WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_cutoff_error_zero_off_transition
    (a : E → Mat n) (χ u : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hχ : EqOn χ (fun _ => 1) U) (x : E) (hx : x ∉ tsupport χ \ U) :
    greenSourceCutoffError a χ u x = 0 := by
  by_cases hs : x ∈ tsupport χ
  · have hxU : x ∈ U := by
      by_contra h
      exact hx ⟨hs,h⟩
    apply greenSourceCutoffError_eq_zero (t := 1)
    filter_upwards [hU.mem_nhds hxU] with z hz
    exact hχ hz
  · apply greenSourceCutoffError_eq_zero (t := 0)
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with z hz
    exact image_eq_zero_of_notMem_tsupport hz

variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreenDifference_source_annular_representation
    (S B : Opens Y) (hBS : B ≤ S) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set Y) g) (hgB : SmoothMetric (B : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)
    (TB : 𝓓'(nativeProductDomain B B,ℝ))
    (hTB : ∀ Ψ : 𝓓(nativeProductDomain B B,ℝ),
      TB (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) B B g hgB Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (B : Set Y))
    (hSymB : ∀ Ψ : 𝓓(nativeProductDomain B B,ℝ),TB Ψ = TB (nativeProductTestSwap B B Ψ))
    (GB : Y × Y → ℝ) (hGB : ContDiffOn ℝ ∞ GB (OffDiagonal (B : Set Y)))
    (hTBoff : TB.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain B,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain B)
        (fun z : Y × Y => chartVolume g z.1*GB z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain B : Set (Y × Y))) ⊤)
    (χ : 𝓓(B,ℝ)) (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hUB : U ⊆ (B : Set Y)) (hVU : closure V ⊆ U)
    (hχ : EqOn (χ : Y → ℝ) (fun _ => 1) U)
    (a : Y → Mat (m+1)) (ha : ContDiff ℝ ∞ a)
    (haG : EqOn a (fun z => (fun i j => divergenceCoeff g z i j : Mat (m+1))) (B : Set Y))
    (H : Compacts Y) (hHV : (H : Set Y) ⊆ V)
    (f : 𝓓_{H}(Y,ℝ)) (q : Y) (hq : q ∈ V) :
    let hHB : (H : Set Y) ⊆ (B : Set Y) := fun y hy => hUB (hVU (subset_closure (hHV hy)))
    let fB : 𝓓(B,ℝ) := TestFunction.ofSupportedIn hHB f
    let K := tsupport (χ : Y → ℝ) \ U
    let L : Y × Y → ℝ := fun p => GB (p.2,p.1)
    let C := nativeMetricGreenDifferenceCorrection a χ G L K
    ContDiffOn ℝ ∞ C (V ×ˢ V) ∧
      nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (enlargeNativeTest hBS fB) q -
        nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB fB q =
          ∫ y in (H : Set Y),(chartVolume g y*f y)*C (q,y) := by
  dsimp only
  let hHB : (H : Set Y) ⊆ (B : Set Y) := fun y hy => hUB (hVU (subset_closure (hHV hy)))
  let fB : 𝓓(B,ℝ) := TestFunction.ofSupportedIn hHB f
  let uB := nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB fB
  let huB := nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) B g hgB TB hTB fB
  let K := tsupport (χ : Y → ℝ) \ U
  let A := (B : Set Y) \ closure V
  let L : Y × Y → ℝ := fun p => GB (p.2,p.1)
  have hVB : V ⊆ (B : Set Y) := subset_closure.trans (hVU.trans hUB)
  have hVS : V ⊆ (S : Set Y) := hVB.trans hBS
  have hA : IsOpen A := B.isOpen.sdiff isClosed_closure
  have hK : IsCompact K := χ.hasCompactSupport.diff hU
  have hKA : K ⊆ A := by
    intro z hz
    exact ⟨χ.tsupport_subset hz.1,fun hv => hz.2 (hVU hv)⟩
  have hGA : ContDiffOn ℝ ∞ G (V ×ˢ A) := hG.mono (by
    intro p hp
    exact ⟨hVS hp.1,hBS hp.2.1,fun he => hp.2.2 (he ▸ subset_closure hp.1)⟩)
  have hL : ContDiffOn ℝ ∞ L (A ×ˢ V) :=
    hGB.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (by
      intro p hp
      refine ⟨hVB hp.2,hp.1.1,?_⟩
      intro he
      have he' : p.2 = p.1 := he
      exact hp.1.2 (he' ▸ subset_closure hp.2))
  have hC := nativeMetricGreenDifferenceCorrection_joint_smooth A V V K hA hV hV
    hK hKA a ha.contDiffOn χ χ.contDiff.contDiffOn G L hGA hL
  have hPDE : EqOn (fun x => -laplace g uB x) (fun x => fB x) (B : Set Y) :=
    nativeMetricGreenSourcePotential_poisson (Nat.succ_pos m) B g hgB TB hTB fB
  have hχf : EqOn (fun x => χ x) (fun _ => 1) (Function.support (fB : Y → ℝ)) := by
    intro y hy
    apply hχ
    apply hVU
    apply subset_closure
    apply hHV
    exact f.tsupport_subset (subset_closure hy)
  let R := nativeMetricGreenDifferenceResidual (Nat.succ_pos m) S g hg B hBS uB huB χ fB
  have hRho (z : Y) : chartVolume g z*R z = greenSourceCutoffError a χ uB z :=
    nativeMetricGreenDifferenceResidual_density_commutator
      (Nat.succ_pos m) S g hg B hBS uB huB χ fB hχf hPDE a ha haG z
  obtain ⟨hIR,hRep⟩ := nativeMetricGreenDifference_annular_source_correction
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff B hBS uB huB χ fB
    hU hUB hχ hPDE q (hVU (subset_closure hq))
  have hPair (z : Y) (hz : z ∈ K) :
      greenSourceCutoffError a χ uB z =
        ∫ y in (H : Set Y),(chartVolume g y*f y)*
          greenSourceCutoffError a χ (fun x => L (x,y)) z := by
    have hzB := χ.tsupport_subset hz.1
    have hzf : z ∉ tsupport (f : Y → ℝ) := by
      intro ht
      exact hz.2 (hVU (subset_closure (hHV (f.tsupport_subset ht))))
    obtain ⟨_,he⟩ := nativeMetricGreenDifference_canonical_commutator_pairing
      B g hgB TB hTB hSymB GB hGB hTBoff H hHB z hzB f hzf a χ
    have hset :
        (∫ y in (H : Set Y),(chartVolume g y*f y)*
          greenSourceCutoffError a χ (fun x => L (x,y)) z) =
        ∫ y,(chartVolume g y*f y)*greenSourceCutoffError a χ (fun x => L (x,y)) z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hf0 : f y = 0 := f.zero_on_compl hy
        rw [hf0,mul_zero,zero_mul])
    exact he.trans hset.symm
  have hglobal :
      (∫ z,G (q,z)*R z*chartVolume g z) =
        ∫ z in K,G (q,z)*greenSourceCutoffError a χ uB z := by
    calc
      _ = ∫ z,G (q,z)*greenSourceCutoffError a χ uB z := by
        apply integral_congr_ae
        filter_upwards with z
        calc
          _ = G (q,z)*(chartVolume g z*R z) := by ring
          _ = _ := by rw [hRho]
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [nativeMetricGreenDifference_cutoff_error_zero_off_transition
          a χ uB U hU hχ z hz,mul_zero])).symm
  have hOuter :
      (∫ z in K,G (q,z)*greenSourceCutoffError a χ uB z) =
        ∫ z in K,G (q,z)*(∫ y in (H : Set Y),(chartVolume g y*f y)*
          greenSourceCutoffError a χ (fun x => L (x,y)) z) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    exact congrArg (fun t : ℝ => G (q,z)*t) (hPair z hz)
  have hGrow : ContinuousOn (fun z : Y => G (q,z)) A :=
    (hGA.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨hq,hz⟩)).continuousOn
  have hρ : ContinuousOn (chartVolume g) V :=
    ((contDiffOn_metric_volume hgB).mono hVB).continuousOn
  have hFubini := nativeMetricGreenDifference_commutator_compact_Fubini
    A V K (H : Set Y) hA hV hK H.isCompact hKA hHV a ha.contDiffOn χ χ.contDiff.contDiffOn
    L hL (fun z => G (q,z)) (chartVolume g) f hGrow hρ f.contDiff.continuous.continuousOn
  change nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
    (enlargeNativeTest hBS fB) q-uB q = -(∫ z,G (q,z)*R z*chartVolume g z) at hRep
  rw [hglobal,hOuter,hFubini.2] at hRep
  refine ⟨hC,?_⟩
  calc
    _ = -(∫ y in (H : Set Y),(chartVolume g y*f y)*
        (∫ z in K,G (q,z)*greenSourceCutoffError a χ (fun x => L (x,y)) z)) := hRep
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun H.isCompact.measurableSet
      intro y _
      change -((chartVolume g y*f y)*
        (∫ z in K,G (q,z)*greenSourceCutoffError a χ (fun x => L (x,y)) z)) =
          (chartVolume g y*f y)*(-(∫ z in K,G (q,z)*greenSourceCutoffError a χ (fun x => L (x,y)) z))
      ring

end WeightedCalderon.DistributionRegularity
end
