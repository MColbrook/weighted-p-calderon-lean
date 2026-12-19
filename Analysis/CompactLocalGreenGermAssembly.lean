module
public import ActualCompactMatchedMetricGreenGerm
public import Proof.CalderonN.LocalChartExtension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Genuine compact-local Green germs glue to ONE GreenGerm for the SAME
kernel and metric. A single constructed room contains each pole and the
ENTIRE compact test support; no finite-sum point-law or diagonal regularity
is assumed. Through-pole local L1 is transferred by equality away from one
null singleton. Density-times-laplacian support retains the literal metric
volume. Codex AI; Mathlib local integrability and
the attributed CalderonN compact-test support theorem are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace CalderonN
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

theorem actual_greenGerm_of_compact_local_germs
    (T : Set X) (hT : IsOpen T) (g : MetricField (m+1))
    (hg : SmoothMetric T g) (G : X×X→ℝ)
    (hSmooth : ContDiffOn ℝ ∞ G (OffDiagonal T))
    (hSym : ∀ z∈OffDiagonal T,G z=G (z.2,z.1))
    (hLocal : ∀ (K : Set X),IsCompact K → K⊆T →
      ∃ (N : Opens X) (H : X×X→ℝ),
        K⊆N ∧ (N : Set X)⊆T ∧ GreenGerm (N : Set X) g H ∧
        EqOn G H (OffDiagonal (N : Set X))) :
    GreenGerm T g G := by
  refine ⟨hSmooth,hSym,?_⟩
  intro y hy
  have hAway : ∀ᵐ x ∂(volume : Measure X),x≠y := by
    rw [ae_iff]
    simp
  refine ⟨?_,?_⟩
  · rw [locallyIntegrableOn_iff hT.isLocallyClosed]
    intro L hLT hL
    let K := L∪{y}
    have hK : IsCompact K := hL.union isCompact_singleton
    have hKT : K⊆T := union_subset hLT (singleton_subset_iff.mpr hy)
    obtain ⟨N,H,hKN,hNT,hH,hEq⟩ := hLocal K hK hKT
    have hyN : y∈N := hKN (Or.inr (mem_singleton y))
    have hLN : L⊆(N : Set X) := subset_union_left.trans hKN
    have hi := (hH.2.2 y hyN).1.integrableOn_compact_subset hLN hL
    apply hi.congr
    filter_upwards [ae_restrict_mem hL.measurableSet,ae_restrict_of_ae hAway]
      with x hx hxy
    exact (hEq ⟨hLN hx,hyN,hxy⟩).symm
  · intro φ hφ hφc hφT
    let K := tsupport φ∪{y}
    have hK : IsCompact K := hφc.union isCompact_singleton
    have hKT : K⊆T := union_subset hφT (singleton_subset_iff.mpr hy)
    obtain ⟨N,H,hKN,hNT,hH,hEq⟩ := hLocal K hK hKT
    have hyN : y∈N := hKN (Or.inr (mem_singleton y))
    have hφN : tsupport φ⊆(N : Set X) := subset_union_left.trans hKN
    have hPoint := (hH.2.2 y hyN).2 φ hφ hφc hφN
    let f := fun x => G (x,y)*(-laplace g φ x)*Real.sqrt (g x).det
    have hzero (x : X) (hx : x∉(N : Set X)) : f x=0 := by
      have hSupp := (density_times_laplace_of_compact_test hT hg hφ hφc hφT).2.2
      have hz : chartVolume g x*laplace g φ x=0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun z => chartVolume g z*laplace g φ z)
          (fun hs => hx (hφN (hSupp hs)))
      calc
        _ = -(G (x,y)*(chartVolume g x*laplace g φ x)) := by
          dsimp only [f,chartVolume]
          ring
        _ = 0 := by rw [hz,mul_zero,neg_zero]
    have he :
        f =ᵐ[volume.restrict (N : Set X)]
          fun x => H (x,y)*(-laplace g φ x)*Real.sqrt (g x).det := by
      filter_upwards [ae_restrict_mem N.isOpen.measurableSet,
        ae_restrict_of_ae hAway] with x hx hxy
      dsimp only [f]
      rw [hEq ⟨hx,hyN,hxy⟩]
    calc
      _ = ∫ x,f x := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hzero x (fun hxN => hx (hNT hxN)))
      _ = ∫ x in (N : Set X),f x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ = ∫ x in (N : Set X),
          H (x,y)*(-laplace g φ x)*Real.sqrt (g x).det := integral_congr_ae he
      _ = φ y := hPoint

end WeightedCalderon.PhysicalExterior
