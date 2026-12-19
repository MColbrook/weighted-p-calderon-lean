module

public import NativeOpenPoleSecondJetSpan
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Actual finite DISTINCT literal native Green poles in any prescribed nonempty open set at coordinate 0, with full harmonic second-jet span and unrestricted value/first jets. No geometry, smooth-source, inverse, frame, column L1 or GreenGerm is supplied. New AI assembly Codex AI adapts root OpenPoleSecondJetSpan finite extraction and first-jet arguments, attributed to root, with Mathlib Apache-2.0 finite independence and pinned OpenAICalderon BSD-3-Clause harmonic-jet algebra reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))


theorem exists_native_finite_actual_open_pointPole_secondJet_basis_zero
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y)) (h0 : (0 : Y) ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (h0U : (0 : Y) ∉ U) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    ∃ (k : ℕ) (a : Fin k → U),
      Function.Injective a ∧
      LinearIndependent ℝ (fun i => offDiagonalOpenPoleSecondJet S.isOpen hg hHK
        hUS 0 h0 h0U (a i)) ∧
      Submodule.span ℝ (range fun i => offDiagonalOpenPoleSecondJet S.isOpen hg hHK
        hUS 0 h0 h0U (a i)) = (CalderonPatch.laplaceOnSecondJet g 0).ker := by
  classical
  dsimp only
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let L := offDiagonalOpenPoleSecondJet S.isOpen hg hHK hUS 0 h0 h0U
  obtain ⟨ι,a,_,hsp,hLI⟩ := exists_linearIndependent' (K := ℝ) L
  let _ : Finite ι := hLI.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.equivFin ι
  have hLI' := hLI.comp d.symm d.symm.injective
  refine ⟨Fintype.card ι,a ∘ d.symm,?_,hLI',?_⟩
  · intro i j hij
    apply hLI'.injective
    exact congrArg L hij
  · have hRange : range (L ∘ (a ∘ d.symm)) = range (L ∘ a) :=
      d.symm.surjective.range_comp (L ∘ a)
    change Submodule.span ℝ (range (L ∘ (a ∘ d.symm))) = _
    rw [hRange,hsp]
    exact native_open_pointPole_secondJet_span_eq_harmonic_kernel_zero
      hn S g hg T hT hSym G hG hToff hConn h0 hU hUne hUS h0U

theorem native_open_pointPole_value_and_first_jets_unrestricted_zero
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y)) (h0 : (0 : Y) ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (h0U : (0 : Y) ∉ U) (c : ℝ) (b : Fin (m+1) → ℝ) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    ∃ v ∈ Submodule.span ℝ (range (offDiagonalOpenPoleSecondJet S.isOpen hg hHK
      hUS 0 h0 h0U)), v.1 = c ∧ v.2.1 = b := by
  dsimp only
  obtain ⟨w,hw,hLw⟩ := CalderonPatch.exists_harmonicJet_with_first g 0 (hg.2 0 h0) b
  let v : CalderonPatch.ScalarSecondJet (m+1) := (c,w.2.1,w.2.2)
  have hLv : CalderonPatch.laplaceOnSecondJet g 0 v = 0 := by
    have he : CalderonPatch.laplaceOnSecondJet g 0 v =
        CalderonPatch.laplaceOnSecondJet g 0 w := by
      rw [CalderonPatch.laplaceOnSecondJet_apply,CalderonPatch.laplaceOnSecondJet_apply]
    exact he.trans hLw
  refine ⟨v,?_,rfl,hw⟩
  rw [native_open_pointPole_secondJet_span_eq_harmonic_kernel_zero
    hn S g hg T hT hSym G hG hToff hConn h0 hU hUne hUS h0U]
  exact LinearMap.mem_ker.mpr hLv

end WeightedCalderon.DistributionRegularity
end
