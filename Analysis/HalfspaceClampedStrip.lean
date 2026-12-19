module

public import HalfspaceClampedBelowState
public import HalfspaceLevelCutoff

/-! Actual two-level native states on the infinite halfspace.
The difference of the genuine upper-clamped H1 states has derivative
only in the positive level strip. The displayed shifted clamp and lower
strip tail are compactly localized BEFORE adding a nonzero level.
Their actual weak rows and strip values are proved with no trace/C0
or globally L2 constant assumption. This confines lower testing to a
genuine attained positive band rather than extending its ellipticity
through zero. No energy inequality or PDE is inferred.
Reuse attributed actual halfspace clamps and native cutoff rows; the
finite-domain strip algebra in NativeNegativeStrip is adapted explicitly.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

def halfspaceStripIncrement {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l k : ℝ) (hl : 0≤l) (hk : 0≤k) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  halfspaceClampedBelowState k hk U-halfspaceClampedBelowState l hl U

theorem halfspaceStripIncrement_base_ae {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l k : ℝ) (hl : 0≤l) (hk : 0≤k) :
    (wkpBaseCoordinateCLM (halfspaceStripIncrement U l k hl hk) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => min (wkpBaseCoordinateCLM U x) k-min (wkpBaseCoordinateCLM U x) l := by
  rw [halfspaceStripIncrement,map_sub]
  filter_upwards [Lp.coeFn_sub
    (wkpBaseCoordinateCLM (halfspaceClampedBelowState k hk U))
    (wkpBaseCoordinateCLM (halfspaceClampedBelowState l hl U)),
    halfspaceClampedBelowState_base_ae k hk U,
    halfspaceClampedBelowState_base_ae l hl U] with x hs hkx hlx
  simpa only [Pi.sub_apply,hkx,hlx] using hs

theorem halfspaceStripIncrement_derivative_ae {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l k : ℝ) (hl : 0≤l) (hk : 0≤k) (hlk : l≤k) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i)
      (halfspaceStripIncrement U l k hl hk) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => if l≤wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<k then
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0 := by
  rw [halfspaceStripIncrement,map_sub]
  filter_upwards [Lp.coeFn_sub
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceClampedBelowState k hk U))
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceClampedBelowState l hl U)),
    halfspaceClampedBelowState_derivative_ae k hk U i,
    halfspaceClampedBelowState_derivative_ae l hl U i] with x hs hkx hlx
  rw [hs,Pi.sub_apply,hkx,hlx]
  by_cases hlow : wkpBaseCoordinateCLM U x<l
  · have hupp := hlow.trans_le hlk
    simp only [if_pos hlow,if_pos hupp,not_le.mpr hlow,false_and,if_false,sub_self]
  · have hlower := le_of_not_gt hlow
    by_cases hupp : wkpBaseCoordinateCLM U x<k
    · simp only [if_pos hupp,if_neg hlow,hlower,true_and,sub_zero]
    · have hnot : ¬(l≤wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<k) :=
        fun h => hupp h.2
      simp only [if_neg hupp,if_neg hlow,if_neg hnot,sub_self]

def halfspaceLocalizedStripClamp {m : ℕ}
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l k : ℝ) (hl : 0≤l) (hk : 0≤k) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  halfspaceLevelCutoff θ (-l) (halfspaceStripIncrement U l k hl hk)

def halfspaceLocalizedLowerStrip {m : ℕ}
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l k : ℝ) (hl : 0≤l) (hk : 0≤k) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  -halfspaceLevelCutoff θ (k-l) (halfspaceStripIncrement U l k hl hk)

private theorem strip_value (u l k : ℝ) (hlk : l≤k) :
    min u k-min u l+l=min (max u l) k := by
  by_cases hul : u≤l
  · rw [min_eq_left (hul.trans hlk),min_eq_left hul,max_eq_right hul,min_eq_left hlk]
    ring
  · have hlu := le_of_not_ge hul
    rw [min_eq_right hlu,max_eq_left hlu]
    ring

theorem halfspaceLocalizedStrip_core_ae {m : ℕ}
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l k : ℝ) (hl : 0≤l) (hk : 0≤k) (hlk : l≤k) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      θ.toFun x=1 → (∀ j,PDE.partialDeriv j θ.toFun x=0) →
      wkpBaseCoordinateCLM (halfspaceLocalizedStripClamp θ U l k hl hk) x=
        min (max (wkpBaseCoordinateCLM U x) l) k ∧
      wkpBaseCoordinateCLM (halfspaceLocalizedLowerStrip θ U l k hl hk) x=
        k-min (max (wkpBaseCoordinateCLM U x) l) k ∧
      ∀ j,
        wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (halfspaceLocalizedStripClamp θ U l k hl hk) x=
            (if l≤wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<k then
              wkpCoordinateCLM (singleDerivIndex (m+1) j) U x else 0) ∧
        wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (halfspaceLocalizedLowerStrip θ U l k hl hk) x=
            (if l≤wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<k then
              -wkpCoordinateCLM (singleDerivIndex (m+1) j) U x else 0) := by
  let C := halfspaceStripIncrement U l k hl hk
  let A := halfspaceLevelCutoff θ (k-l) C
  have hneg := ae_all_iff.mpr fun a : DerivIndex (m+1) 1 =>
    show (wkpCoordinateCLM a (-A) : EuclideanSpace ℝ (Fin (m+1))→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => -wkpCoordinateCLM a A x by
      rw [map_neg]
      simpa only [Pi.neg_apply] using! Lp.coeFn_neg (wkpCoordinateCLM a A)
  have hDC := ae_all_iff.mpr fun j => halfspaceStripIncrement_derivative_ae U l k hl hk hlk j
  have hDN := ae_all_iff.mpr fun j => halfspaceLevelCutoff_derivative_ae θ (-l) C j
  have hDT := ae_all_iff.mpr fun j => halfspaceLevelCutoff_derivative_ae θ (k-l) C j
  filter_upwards [halfspaceStripIncrement_base_ae U l k hl hk,
    halfspaceLevelCutoff_base_ae θ (-l) C,
    halfspaceLevelCutoff_base_ae θ (k-l) C,hneg,hDC,hDN,hDT] with x hc hn ht hneg hd hdn hdt
  intro hθ hdθ
  have hvalue := strip_value (wkpBaseCoordinateCLM U x) l k hlk
  have hnb : wkpBaseCoordinateCLM (halfspaceLocalizedLowerStrip θ U l k hl hk) x=
      -wkpBaseCoordinateCLM A x := by
    simpa only [halfspaceLocalizedLowerStrip,A,C,wkpBaseCoordinateCLM_apply] using!
      hneg (baseIndex (m+1) 1)
  refine ⟨?_,?_,?_⟩
  · change wkpBaseCoordinateCLM (halfspaceLevelCutoff θ (-l) C) x=_
    rw [hn,hθ,one_mul]
    change wkpBaseCoordinateCLM C x=_ at hc
    rw [hc]
    linarith only [hvalue]
  · rw [hnb,ht,hθ,one_mul]
    change wkpBaseCoordinateCLM C x=_ at hc
    rw [hc]
    linarith only [hvalue]
  · intro j
    have hnrow := hdn j
    have htrow := hdt j
    simp only [PDE.iteratedPartialDeriv] at hnrow htrow
    rw [hθ,hdθ j,one_mul,zero_mul,add_zero,hd j] at hnrow htrow
    constructor
    · exact hnrow
    · change wkpCoordinateCLM (singleDerivIndex (m+1) j) (-A) x=_
      rw [hneg,htrow]
      split_ifs <;> simp only [neg_zero]

end WeightedCalderon.CriticalRegularity
