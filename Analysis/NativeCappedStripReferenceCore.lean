module

public import NativeCappedStripReferenceData
public import ReferenceComponentInterval
public import LocalReferencePositionCalculus

/-! Literal raw-source values, chain and curl of ONE constructed strip.
The smooth joint reference is genuinely constructed from the source.
Real coordinate/interval calculus identifies the SAME native P/R/T with
the original weighted Piola integrals and true strip rows. On the active
positive strip the actual smooth extension equals the raw reference,
including its Frechet derivative. Off it the actual weak tail rows vanish,
so NO bound or extension match for the untruncated original state is needed.
No smooth extension, primitive data, chain/curl or numerical estimate is supplied.
Codex AI; attributed actual source/local native reuse.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem actual_native_capped_strip_reference_core {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin (m+1))→ℝ) (hb : ContDiff ℝ ∞ b)
    (r : EuclideanSpace ℝ (Fin (m+1))→EuclideanSpace ℝ (Fin (m+1)))
    (hr : ContDiff ℝ ∞ r) (j : Fin (m+1))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (M0 : ℝ) (hMM : M0<M) (hkM : k ≤ M0) :
    let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε hL b hb r hr j
      K hK hKt M Y N lo k hlo hk hlok θ
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      Y.val (baseIndex (m+1) 1) x∈K →
      θ.toFun x=1 → (∀ a,PDE.partialDeriv a θ.toFun x=0) →
      (∀ a,Y.val (singleDerivIndex (m+1) a) x=EuclideanSpace.single a 1) →
      (∀ i,wkpBaseCoordinateCLM (d.native.P i) x=
        ∫ t in k..min (max (N.val (baseIndex (m+1) 1) x) lo) k,
          cappedUnshiftedChartFlux E p ε L b
            (Y.val (baseIndex (m+1) 1) x,
              r (Y.val (baseIndex (m+1) 1) x)+t • EuclideanSpace.single j 1) i) ∧
      (∀ i a,wkpBaseCoordinateCLM (d.native.R i a) x=
        (∫ t in k..min (max (N.val (baseIndex (m+1) 1) x) lo) k,
          fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
            (yy,r yy+t • EuclideanSpace.single j 1))
              (Y.val (baseIndex (m+1) 1) x) (EuclideanSpace.single a 1)) i) ∧
      wkpBaseCoordinateCLM d.native.T x=
        k-min (max (N.val (baseIndex (m+1) 1) x) lo) k ∧
      (∀ a,wkpCoordinateCLM (singleDerivIndex (m+1) a) d.native.T x=
        if lo ≤ N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then
          -N.val (singleDerivIndex (m+1) a) x else 0) ∧
      (∀ i a,cappedUnshiftedChartFlux E p ε L b
          (Y.val (baseIndex (m+1) 1) x,
            r (Y.val (baseIndex (m+1) 1) x)+
              N.val (baseIndex (m+1) 1) x • EuclideanSpace.single j 1) i*
        wkpCoordinateCLM (singleDerivIndex (m+1) a) d.native.T x=
          wkpBaseCoordinateCLM (d.native.R i a) x-
            wkpCoordinateCLM (singleDerivIndex (m+1) a) (d.native.P i) x) ∧
      (∀ i a c,wkpCoordinateCLM (singleDerivIndex (m+1) c) (d.native.R i a) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) a) (d.native.R i c) x=
        if lo ≤ N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then
          N.val (singleDerivIndex (m+1) c) x*
            (fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r j)
              (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x)
                (EuclideanSpace.single a 1,0)) i-
          N.val (singleDerivIndex (m+1) a) x*
            (fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r j)
              (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x)
                (EuclideanSpace.single c 1,0)) i
        else 0) := by
  let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε hL b hb r hr j
    K hK hKt M Y N lo k hlo hk hlok θ
  filter_upwards [d.native.core] with x hd
  intro hy hθ hdθ hbasis
  let y := Y.val (baseIndex (m+1) 1) x
  let s := N.val (baseIndex (m+1) 1) x
  let nc := min (max s lo) k
  have hnc0 : 0 ≤ nc := le_min (hlo.trans (le_max_right _ _)) hk
  have hnck : nc ≤ k := min_le_right _ _
  have hnclo : lo ≤ nc := le_min (le_max_right _ _) hlok
  have hncM : |nc|<M := by rw [abs_of_nonneg hnc0];exact (hnck.trans hkM).trans_lt hMM
  have hkM' : |k|<M := by rw [abs_of_nonneg hk];exact hkM.trans_lt hMM
  rcases hd (d.native.subset hy) hncM hkM' hθ hdθ hbasis with
    ⟨hP,hR,hT,hDT,hchain,hcurl,_hzero⟩
  have hInterval (t : ℝ) (ht : t∈Set.uIcc k nc) : |t|<M := by
    rw [Set.uIcc_comm,Set.uIcc_of_le hnck] at ht
    have ht0 : 0 ≤ t := hnc0.trans ht.1
    rw [abs_of_nonneg ht0]
    exact (ht.2.trans hkM).trans_lt hMM
  have hActive (ha : lo ≤ s ∧ s<k) : |s|<M := by
    rw [abs_of_nonneg (hlo.trans ha.1)]
    exact (ha.2.trans_le hkM).trans hMM
  refine ⟨?_,?_,hT,hDT,?_,?_⟩
  · intro i
    rw [hP i,normalReferencePrimitive_component_level_difference d.G
      (d.smooth.of_le (by simp)) y k nc i]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [d.value y (d.subset hy) t (hInterval t ht).le]
  · intro i a
    have heq : normalReferencePositionPrimitive d.G (EuclideanSpace.single a 1) (y,nc)-
        normalReferencePositionPrimitive d.G (EuclideanSpace.single a 1) (y,k)=
        ∫ t in k..nc,fderiv ℝ
          (fun yy => cappedUnshiftedChartFlux E p ε L b
            (yy,r yy+t • EuclideanSpace.single j 1)) y (EuclideanSpace.single a 1) := by
      rw [normalReferencePositionPrimitive_level_difference d.G d.smooth]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [d.derivative y (d.subset hy) t (hInterval t ht)]
      exact fderiv_actual_capped_normal_reference_position E hE hEi p ε L hε hL b hb r hr
        j y (d.target (d.subset hy)) t (EuclideanSpace.single a 1)
    rw [hR i a]
    simpa only [PiLp.sub_apply] using! congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i) heq
  · intro i a
    have hh := hchain i a
    by_cases ha : lo ≤ s ∧ s<k
    · rw [d.value y (d.subset hy) s (hActive ha).le] at hh
      exact hh
    · dsimp only [s] at ha
      rw [hDT a,if_neg ha,mul_zero]
      rw [hDT a,if_neg ha,mul_zero] at hh
      exact hh
  · intro i a c
    have hh := hcurl i a c
    by_cases ha : lo ≤ s ∧ s<k
    · have hDer := d.derivative y (d.subset hy) s (hActive ha)
      dsimp only [y,s] at hDer
      dsimp only [s] at ha
      rw [if_pos ha] at hh ⊢
      rw [hDer] at hh
      exact hh
    · dsimp only [s] at ha
      rw [if_neg ha] at hh ⊢
      exact hh

end WeightedCalderon.CriticalRegularity
