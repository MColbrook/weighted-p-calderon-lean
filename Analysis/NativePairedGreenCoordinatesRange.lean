module

public import OffDiagonalFiniteGreenPoleFamily
public import NativeOpenPoleJetsAtPoint
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! A constructed finite family of literal native Green poles with real coefficients realizes the full harmonic second-jet space at an arbitrary point q. Actual poles, distinctness, observation neighborhood, smoothness and harmonicity are derived from original native D-prime Green data. AI assembly Codex AI adapts root FiniteGreenPoleRange, with root authorship disclosed and accepted finiteScalarFamily linear algebra reused. No column L1/GreenGerm or source/frame certificate. -/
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


theorem exists_native_finite_pole_family_with_full_secondJet_range_at_point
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

    (hConn : IsConnected (S : Set Y)) (q : Y) (hq : q ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (hqU : q ∉ U) :
    ∃ (k : ℕ) (a : Fin k → U) (V : Set Y) (hV : IsOpen V) (hqV : q ∈ V)
      (hu : ∀ c : Fin k → ℝ,ContDiffOn ℝ ∞
        (finiteScalarFamily (fun i x => G (x,(a i : Y))) c) V),
      Function.Injective a ∧ V ⊆ (S : Set Y) ∧
      (∀ x ∈ V,∀ i,x ≠ (a i : Y)) ∧
      (∀ c : Fin k → ℝ,Harmonic V g
        (finiteScalarFamily (fun i x => G (x,(a i : Y))) c)) ∧
      (CalderonPatch.sourceSecondJet hV hqV
        (finiteScalarFamily (fun i x => G (x,(a i : Y)))) hu).range =
          (CalderonPatch.laplaceOnSecondJet g q).ker := by
  classical
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  obtain ⟨k,a,ha,hLI,hSpan⟩ :=
    exists_native_finite_actual_open_pointPole_secondJet_basis_at_point
      hn S g hg T hT hSym G hG hToff hConn q hq hU hUne hUS hqU
  let poles : Fin k → Y := fun i => a i
  let V := (S : Set Y) \ range poles
  have hV : IsOpen V := S.isOpen.sdiff (finite_range poles).isClosed
  have hqV : q ∈ V := by
    refine ⟨hq,?_⟩
    rintro ⟨i,hi⟩
    exact hqU (hi ▸ (a i).property)
  have hVS : V ⊆ (S : Set Y) := sdiff_subset
  have hAvoid : ∀ x ∈ V,∀ i,x ≠ poles i := by
    intro x hx i he
    exact hx.2 ⟨i,he.symm⟩
  let f : Fin k → Y → ℝ := fun i x => G (x,poles i)
  have hH : ∀ c : Fin k → ℝ,Harmonic V g (finiteScalarFamily f c) :=
    offDiagonal_finite_green_pole_family_harmonic S.isOpen hV hVS hg hHK poles
      (fun i => hUS (a i).property) hAvoid
  have hf : ∀ i,ContDiffOn ℝ ∞ (f i) V := by
    intro i
    have hs : V ⊆ (S : Set Y) \ {poles i} :=
      fun x hx => ⟨hVS hx,fun he => hAvoid x hx i (mem_singleton_iff.mp he)⟩
    exact (hHK.harmonic_left S.isOpen hg (hUS (a i).property)).1.mono hs
  let hu := finiteScalarFamily_contDiffOn f hf
  refine ⟨k,a,V,hV,hqV,hu,ha,hVS,hAvoid,hH,?_⟩
  rw [sourceSecondJet_finiteScalarFamily_range hV hqV f hf]
  have hJet (i : Fin k) :
      CalderonPatch.smoothSecondJet hV hqV (f i) (hf i) =
        offDiagonalOpenPoleSecondJet S.isOpen hg hHK hUS q hq hqU (a i) := by
    apply CalderonPatch.smoothSecondJet_congr_germ
    exact Filter.EventuallyEq.rfl
  simpa only [hJet] using hSpan

end WeightedCalderon.DistributionRegularity
end
