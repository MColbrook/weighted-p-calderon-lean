module

public import SlowInverseFamily
public import LeadingInverseFamily
public import ParametricLocal

/-!
# Actual corrected inverse as a linear map plus a periodic smooth family

The fast-variable correction is genuinely periodic. Its smoothness on
the h strip follows from the actual jointly smooth slow inverse. A
cutoff localizes this proved family near any compact parameter tube,
preserving fast periodicity and all local derivatives.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

def correctedInverseRemainderFamily (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  leadingInverseCorrection n p hp z.2 + C.inverseCorrectionFamily
    (euclideanAverageInverseCLM n p z.1.1 + z.1.2 • leadingInverseCorrection n p hp z.2, z.1.2)

theorem correctedInverseRemainderFamily_contDiffOn (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) :
    ContDiffOn ℝ ∞ (correctedInverseRemainderFamily n p hp ell theta C)
      (C.parameterStrip ×ˢ (univ : Set ℝ)) := by
  let A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun z => euclideanAverageInverseCLM n p z.1.1 + z.1.2 • leadingInverseCorrection n p hp z.2
  have hQ0 : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      leadingInverseCorrection n p hp z.2) := (leadingInverseCorrection_contDiff n p hp).comp contDiff_snd
  have hA : ContDiff ℝ ∞ A :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add (contDiff_fst.snd.smul hQ0)
  intro z hz
  have hQ := C.inverseCorrectionFamily_contDiffAt (A z) z.1.2 hz.1
  convert! (hQ0.contDiffAt.add (hQ.comp z (hA.contDiffAt.prodMk contDiffAt_fst.snd))).contDiffWithinAt using 1

theorem correctedInverseRemainderFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (z : EuclideanSpace ℝ (Fin (n + 2)) × ℝ) :
    Function.Periodic (fun s => correctedInverseRemainderFamily n p hp ell theta C (z, s)) (flattenFastPeriod p) := by
  intro s
  have hQ : leadingInverseCorrection n p hp (s + flattenFastPeriod p) = leadingInverseCorrection n p hp s := by
    convert! leadingInverseCorrection_periodic n p hp s using 1
  change leadingInverseCorrection n p hp (s + flattenFastPeriod p) + C.inverseCorrectionFamily
      (euclideanAverageInverseCLM n p z.1 + z.2 • leadingInverseCorrection n p hp (s + flattenFastPeriod p), z.2) = _
  rw [hQ]
  rfl

theorem correctedFlattenInverse_decomposition (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    correctedFlattenInverse n p hp ell theta C h hh hsmall y = euclideanAverageInverseCLM n p y +
      h • correctedInverseRemainderFamily n p hp ell theta C ((y, h), y 1 / h) := by
  have hInv : correctedFlattenInverse n p hp ell theta C h hh hsmall y =
      C.inverseFamily (euclideanFlattenInverse n p hp h y, h) := by
    rw [C.inverseFamily_apply _ h hsmall]
    rfl
  rw [hInv, euclideanFlattenInverse_decomposition n p hp h hh,
    C.inverseFamily_eq_id_add _ h hsmall]
  unfold correctedInverseRemainderFamily
  module

theorem exists_localized_correctedInverseRemainder (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (δ : ℝ) (hδ : δ < C.radius)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
      (V : Set (EuclideanSpace ℝ (Fin (n + 2)) × ℝ)),
      ContDiff ℝ ∞ R ∧ IsFastPeriodicFamily (flattenFastPeriod p) R ∧
      IsOpen V ∧ K ×ˢ Icc (-δ) δ ⊆ V ∧ V ⊆ C.parameterStrip ∧
      ∀ z ∈ V, ∀ s : ℝ,
        R ((z.1, s), z.2) = correctedInverseRemainderFamily n p hp ell theta C (z, s) := by
  have hsub : K ×ˢ Icc (-δ) δ ⊆ C.parameterStrip := by
    intro z hz
    exact lt_of_le_of_lt (abs_le.mpr hz.2) hδ
  obtain ⟨χ, V, hχ, hχc, hχU, hV, hKV, hVU, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact (K ×ˢ Icc (-δ) δ) C.parameterStrip
      (hK.prod isCompact_Icc) C.parameterStrip_isOpen hsub
  let F := correctedInverseRemainderFamily n p hp ell theta C
  have hF : ContDiffOn ℝ ∞ F (C.parameterStrip ×ˢ (univ : Set ℝ)) :=
    correctedInverseRemainderFamily_contDiffOn n p hp ell theta C
  let Φ : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun z => χ z.1 • F z
  have hΦ : ContDiff ℝ ∞ Φ := Parametric.contDiff_cutoff_smul C.parameterStrip C.parameterStrip_isOpen
    χ hχ hχU F hF
  let R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun z => Φ ((z.1.1, z.2), z.1.2)
  have hswap : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      ((z.1.1, z.2), z.1.2)) := (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  have hR : ContDiff ℝ ∞ R := by convert! hΦ.comp hswap using 1
  have hRp : IsFastPeriodicFamily (flattenFastPeriod p) R := by
    intro h y s
    have hper : F ((y, h), s + flattenFastPeriod p) = F ((y, h), s) := by
      convert! correctedInverseRemainderFamily_periodic n p hp ell theta C (y, h) s using 1
    change χ (y, h) • F ((y, h), s + flattenFastPeriod p) = χ (y, h) • F ((y, h), s)
    rw [hper]
  refine ⟨R, V, hR, hRp, hV, hKV, hVU, ?_⟩
  rintro ⟨y, h⟩ hz s
  change χ (y, h) • F ((y, h), s) = F ((y, h), s)
  rw [hχone hz, one_smul]

end

end WeightedCalderon.Profile
