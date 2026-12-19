module
public import PhysicalGaugeOverlap
/-! Source overlap alternative of manuscript Lemma6.2, localized to a genuine
connected ball about the regular closure point. Connectedness of an entire
supplied source window is removed: an actual ball and the true restricted
overlap are constructed before scalar unique continuation.
The actual physical isometry and original regular nonlinear backgrounds
remain source-lemma hypotheses. No isometry-from-Green or global-uniqueness
construction is claimed. Codex AI; the separately reviewed physical
gauge, scalar Carleman/Piola and Mathlib topology retain their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physical_gauge_identity_near_regular_overlap (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (Vs Ut : TopologicalSpace.Opens (Space n))
    (γs γt us ut : Space n → ℝ)
    (hγs : ContDiffOn ℝ ∞ γs (Vs : Set (Space n)))
    (hγt : ContDiffOn ℝ ∞ γt (Ut : Set (Space n)))
    (hus : ContDiffOn ℝ ∞ us (Vs : Set (Space n)))
    (hut : ContDiffOn ℝ ∞ ut (Ut : Set (Space n)))
    (hγspos : ∀ x ∈ Vs, 0 < γs x) (hγtpos : ∀ x ∈ Ut, 0 < γt x)
    (hns : ∀ x ∈ Vs, gradient us x ≠ 0) (hnt : ∀ x ∈ Ut, gradient ut x ≠ 0)
    (heqs : ∀ φ : SmoothTest Vs,
      (∫ x : Space n, ⟪flux p (γs x) (gradient us x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (heqt : ∀ φ : SmoothTest Ut,
      (∫ x : Space n, ⟪flux p (γt x) (gradient ut x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F (Vs : Set (Space n)))
    (hMap : MapsTo F (Vs : Set (Space n)) (Ut : Set (Space n)))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric (linearizedMetric p γt (gradient ut)) F) (Vs : Set (Space n)))
    (O : Set (Space n)) (hO : IsOpen O) (hOV : O ⊆ Vs)
    (hFknown : EqOn F id O) (huknown : EqOn us ut O)
    (P : Space n) (hPV : P ∈ Vs) (hPO : P ∈ closure O) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ Vs ∧ IsConnected (Metric.ball P r) ∧ EqOn F id (Metric.ball P r) ∧
      EqOn us ut (Metric.ball P r) ∧ EqOn γs γt (Metric.ball P r) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr,hBV⟩ := Metric.isOpen_iff.mp Vs.isOpen P hPV
  let W : TopologicalSpace.Opens (Space n) := ⟨Metric.ball P r,Metric.isOpen_ball⟩
  have hconnW : IsConnected (W : Set (Space n)) := Metric.isConnected_ball hr
  let O1 : Set (Space n) := O ∩ Metric.ball P r
  have hO1 : IsOpen O1 := hO.inter Metric.isOpen_ball
  have hPO1 : P ∈ closure O1 := by
    apply mem_closure_iff.mpr
    intro N hN hPN
    obtain ⟨x,hx⟩ := mem_closure_iff.mp hPO (N ∩ Metric.ball P r)
      (hN.inter Metric.isOpen_ball) ⟨hPN,Metric.mem_ball_self hr⟩
    exact ⟨x,hx.1.1,hx.2,hx.1.2⟩
  have heqW : ∀ φ : SmoothTest W,
      (∫ x : Space n,⟪flux p (γs x) (gradient us x),gradient (φ : Space n → ℝ) x⟫_ℝ)=0 := by
    intro φ
    exact heqs ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hBV⟩
  obtain ⟨s,hs,hsW,hId,hUs,hGs⟩ := physical_gauge_eq_near_open_overlap hn p hp
    W Ut hconnW γs γt us ut (hγs.mono hBV) hγt (hus.mono hBV) hut
    (fun x hx => hγspos x (hBV hx)) hγtpos
    (fun x hx => hns x (hBV hx)) hnt heqW heqt
    F (hF.mono hBV) (fun x hx => hMap (hBV hx))
    (fun x hx => hmetric (hBV hx))
    O1 hO1 (fun _ hx => hx.2) (fun _ hx => hFknown hx.1)
    (fun _ hx => huknown hx.1) P (Metric.mem_ball_self hr) hPO1
  exact ⟨s,hs,hsW.trans hBV,Metric.isConnected_ball hs,hId,hUs,hGs⟩

end WeightedCalderon.ConductivityMetric
end
