import HarmonicRows036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

def localRows (v : LocalL2) (c : Fin 3) : ScalarRows :=
  fun j z => blockRead (v z) j c

def lowRows (v : LocalL2) (B : ZeroMatrix) (ε : ℝ) (c : Fin 3) : ScalarRows :=
  fun r z => ε * inner ℝ (v z) (B z (vectorAt r c))

theorem local_mem (v : LocalL2) (c : Fin 3) (j : Fin 4) :
    MemLp (localRows v c j) 2 volume :=
  (EuclideanSpace.proj (pack (j,c)) : Fibre →L[ℝ] ℝ).comp_memLp v

theorem low_sob {U : Set Plane} {B : ZeroMatrix} (hu : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (v : LocalL2) (s : ℝ)
    (h : ∀ (j : Fin 4) (c : Fin 3), nativeLocalFourierSobolev U (localRows v c j) s)
    (ε : ℝ) (c : Fin 3) (r : Fin 4) :
    nativeLocalFourierSobolev U (lowRows v B ε c r) s := by
  have hf (i : Fin 12) : nativeLocalFourierSobolev U (fun z => v z i) s := by
    obtain ⟨⟨j,b⟩,rfl⟩ := pack.surjective i
    exact h j b
  let e := vectorAt r c
  let q := fun i z => ε * (B z e) i
  have hq (i : Fin 12) : ContDiffOn ℝ ∞ (q i) U :=
    contDiffOn_const.mul ((EuclideanSpace.proj i : Fibre →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hB.clm_apply contDiffOn_const))
  have hw : lowRows v B ε c r = fun z => ∑ i : Fin 12, q i z * v z i := by
    funext z
    dsimp only [lowRows,q,e]
    rw [PiLp.inner_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_left_comm,mul_comm]
  rw [hw]
  exact nativeLocalFourierSobolev_finsetSum _ U s
    (fun i z => q i z * v z i) (fun i => nativeLocalFourierSobolev_mul_contDiffOn hu (hf i) (hq i))

theorem low_integrable {U : Set Plane} {f : Plane → ℝ} (h : CovariantWeakSobolev.LocallyL2 U f)
    {t : Plane → ℝ} (ht : Continuous t) (hc : HasCompactSupport t)
    (hs : tsupport t ⊆ U) : Integrable (fun z => f z * t z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport t) ?_).mp
  · have h1 := h _ hc hs
    have h2 : MemLp t 2 (volume.restrict (tsupport t)) :=
      (ht.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
    exact h1.integrable_mul h2
  · intro z hz
    exact subset_tsupport t (by intro e; exact hz (by simp [e]))

theorem derivative_product {U : Set Plane} (f : Plane → ℝ)
    (h : CovariantWeakSobolev.LocallyL2 U f) (test : Plane → ℝ)
    (ht : ContDiff ℝ ∞ test) (hc : HasCompactSupport test) (hs : tsupport test ⊆ U)
    (v : Plane) :
    Integrable (fun z => f z * (fderiv ℝ test z v)) volume := by
  have hd : tsupport (fun z => fderiv ℝ test z v) ⊆ tsupport test := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    apply tsupport_fderiv_subset ℝ
    exact subset_tsupport _ (by intro e; exact hz (by simp [e]))
  have hw : ContDiff ℝ ∞ (fun z => fderiv ℝ test z v) :=
    (ht.fderiv_right (by simp)).clm_apply contDiff_const
  exact low_integrable h hw.continuous (hc.of_isClosed_subset (isClosed_tsupport _) hd) (hd.trans hs)

#print axioms localRows
#print axioms lowRows
#print axioms local_mem
#print axioms low_sob
#print axioms low_integrable
#print axioms derivative_product
end Knot036.Harmonic
end
