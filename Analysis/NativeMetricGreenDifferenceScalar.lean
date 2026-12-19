module
public import NativeMetricGreenDifferenceKernel
/-! Smooth scalar extension of the difference of two actual native Green
readings. The annular source identity and genuine weighted test separation
prove agreement off the diagonal. Full native distribution equality is
kept separate until LF tensor-test density is proved.
Codex AI, with attributed predecessors. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))
theorem nativeMetricGreenDifference_scalar_comparison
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
    (haG : EqOn a (fun z => (fun i j => divergenceCoeff g z i j : Mat (m+1))) (B : Set Y)) :
    let K := tsupport (χ : Y → ℝ) \ U
    let L : Y × Y → ℝ := fun p => GB (p.2,p.1)
    let C := nativeMetricGreenDifferenceCorrection a χ G L K
    ContDiffOn ℝ ∞ C (V ×ˢ V) ∧
      EqOn (fun p : Y × Y => G p-GB p) C (OffDiagonal V) := by
  dsimp only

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
  let C := nativeMetricGreenDifferenceCorrection a χ G L K
  refine ⟨hC,?_⟩
  rintro ⟨q,y⟩ hp
  have hq : q ∈ V := hp.1
  let O : Opens Y := ⟨V \ {q},hV.sdiff isClosed_singleton⟩
  have hGrow : ContDiffOn ℝ ∞ (fun x : Y => G (q,x)) (O : Set Y) :=
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx =>
      ⟨hVS hq,hVS hx.1,fun he => hx.2 (mem_singleton_iff.mpr he.symm)⟩)
  have hGBrow : ContDiffOn ℝ ∞ (fun x : Y => GB (q,x)) (O : Set Y) :=
    hGB.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx =>
      ⟨hVB hq,hVB hx.1,fun he => hx.2 (mem_singleton_iff.mpr he.symm)⟩)
  have hCrow : ContDiffOn ℝ ∞ (fun x : Y => C (q,x)) (O : Set Y) :=
    hC.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨hq,hx.1⟩)
  have hρ : ContDiffOn ℝ ∞ (chartVolume g) (O : Set Y) :=
    (contDiffOn_metric_volume hgB).mono (fun _ hx => hVB hx.1)
  have hρne : ∀ x ∈ (O : Set Y),chartVolume g x ≠ 0 :=
    fun x hx => metricDensity_nonzero B g hgB x (hVB hx.1)
  have hF : ContDiffOn ℝ ∞ (fun x => G (q,x)-GB (q,x)-C (q,x)) (O : Set Y) :=
    (hGrow.sub hGBrow).sub hCrow
  have hTest : ∀ φ : 𝓓(O,ℝ),
      (∫ x,φ x*(chartVolume g x*(G (q,x)-GB (q,x)-C (q,x)))) = 0 := by
    intro φ
    let H : Compacts Y := ⟨tsupport (φ : Y → ℝ),φ.hasCompactSupport⟩
    let ff : 𝓓_{H}(Y,ℝ) :=
      ⟨φ,φ.contDiff,fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
    let hHV : (H : Set Y) ⊆ V := fun x hx => (φ.tsupport_subset hx).1
    let hHB : (H : Set Y) ⊆ (B : Set Y) :=
      fun x hx => hUB (hVU (subset_closure (hHV hx)))
    let fB : 𝓓(B,ℝ) := TestFunction.ofSupportedIn hHB ff
    have hqfB : q ∉ tsupport (fB : Y → ℝ) := by
      intro ht
      have htφ : q ∈ tsupport (φ : Y → ℝ) := ht
      exact (φ.tsupport_subset htφ).2 (mem_singleton q)
    obtain ⟨hi,hKern⟩ := nativeMetricGreenDifference_source_kernel_difference_off_support
      S B hBS g hg hgB T hT hSym G hG hToff TB hTB hSymB GB hGB hTBoff
      fB q (hVB hq) hqfB
    obtain ⟨_,hAn⟩ := nativeMetricGreenDifference_source_annular_representation
      S B hBS g hg hgB T hT hSym G hG hToff TB hTB hSymB GB hGB hTBoff
      χ U V hU hV hUB hVU hχ a ha haG H hHV ff q hq
    change nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
      (enlargeNativeTest hBS fB) q -
        nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB fB q =
          ∫ x in (H : Set Y),(chartVolume g x*φ x)*C (q,x) at hAn
    change nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
      (enlargeNativeTest hBS fB) q -
        nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB fB q =
          ∫ x,(G (q,x)-GB (q,x))*φ x*chartVolume g x at hKern
    have hset : (∫ x in (H : Set Y),(chartVolume g x*φ x)*C (q,x)) =
        ∫ x,(chartVolume g x*φ x)*C (q,x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hz,mul_zero,zero_mul])
    have heq : (∫ x,(G (q,x)-GB (q,x))*φ x*chartVolume g x) =
        ∫ x,(chartVolume g x*φ x)*C (q,x) :=
      hKern.symm.trans (hAn.trans hset)
    change Integrable (fun x => (G (q,x)-GB (q,x))*φ x*chartVolume g x) at hi
    have hiC0 := nativeMetricGreenDifference_compact_mul_integrable O
      (fun x => chartVolume g x*C (q,x)) (hρ.mul hCrow) φ
    have hiC : Integrable (fun x => (chartVolume g x*φ x)*C (q,x)) :=
      hiC0.congr (Filter.Eventually.of_forall (fun x => by ring))
    calc
      _ = ∫ x,((G (q,x)-GB (q,x))*φ x*chartVolume g x -
          (chartVolume g x*φ x)*C (q,x)) := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = (∫ x,(G (q,x)-GB (q,x))*φ x*chartVolume g x) -
          ∫ x,(chartVolume g x*φ x)*C (q,x) := integral_sub hi hiC
      _ = 0 := sub_eq_zero.mpr heq
  have hzero := nativeMetricGreenDifference_weighted_test_separation O (chartVolume g)
    (fun x => G (q,x)-GB (q,x)-C (q,x)) hρ hρne hF hTest
  have hyO : y ∈ (O : Set Y) :=
    ⟨hp.2.1,fun he => hp.2.2 (mem_singleton_iff.mp he).symm⟩
  have hz : G (q,y)-GB (q,y)-C (q,y) = 0 := hzero hyO
  exact sub_eq_zero.mp hz

end WeightedCalderon.DistributionRegularity
end
