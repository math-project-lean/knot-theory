import KnotHolonomy.ContractRevision20261020.NativeScalarWeakLocalSobolev
import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials

/-! Local L4 membership follows from the SAME actual weak scalar
partials. A genuine compact cutoff reduces the local statement to the
verified original weak H1 graph estimate. No global L2 class is presumed
for the unlocalized field. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeWeakH1Sobolev

theorem nativeLocalWeakScalar_compact_memLp_four
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ) (df : Fin 4 → Model 4 → ℝ)
    (hf : LocallyL2 U f) (hdf : ∀ i, LocallyL2 U (df i))
    (hweak : ∀ (i : Fin 4) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, df i z*test z) = -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    (C : Set (Model 4)) (hC : IsCompact C) (hCU : C ⊆ U) :
    MemLp f 4 (volume.restrict C) := by
  obtain ⟨psi,hpsi,hcompact,hsub,hone,hrange⟩ := nativeCompactCutoff_exists C U hC hU hCU
  let F := fun z => psi z*f z
  let D := fun i z => psi z*df i z+fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)*f z
  have hFD (i : Fin 4) : MemLp F 2 volume ∧ MemLp (D i) 2 volume :=
    nativeLocalWeakDirectional_cutoff_memLp U f (df i)
      (EuclideanSpace.basisFun (Fin 4) ℝ i) hf (hdf i) psi hpsi hcompact hsub
  have hF := (hFD 0).1
  have hD := fun i => (hFD i).2
  have hW : ∀ (i : Fin 4) (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      (∫ z, F z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        -(∫ z, D i z*test z) := by
    intro i test htest hctest
    have h := nativeLocalWeakDirectional_cutoff_allSmooth_test_identity U f (df i)
      (EuclideanSpace.basisFun (Fin 4) ℝ i) hf (hdf i) (hweak i)
      psi hpsi hcompact hsub test htest
    change (∫ z, D i z*test z) = -(∫ z, F z*fderiv ℝ test z _) at h
    linarith
  obtain ⟨L,hL,hbound⟩ := nativeScalarCompactTest_L4_compact_bound C hC
  have hFfour : MemLp F 4 (volume.restrict C) :=
    (hbound F D hF hD hW).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL)
        (ENNReal.add_lt_top.mpr ⟨hF.eLpNorm_lt_top,
          ENNReal.sum_lt_top.mpr (fun i _ => (hD i).eLpNorm_lt_top)⟩))
  have heq : F =ᵐ[volume.restrict C] f := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    change psi z*f z = f z
    rw [hone z hz,one_mul]
  exact (memLp_congr_ae heq).mp hFfour

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalCoverFourMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalCoverFourBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Every nonterminal member of the SAME original canonical cover
family is locally L4 on compact FULL-cover sets, including the axis. -/
theorem originalSobolev_canonicalCoverScalar_compact_memLp_four
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out)
      4 (volume.restrict C) :=
  nativeLocalWeakScalar_compact_memLp_four _
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    (nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out)
    (fun i => nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out)
    (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u j.castSucc index out)
    (fun i => originalSobolev_canonicalCoverScalarPartial_locallyL2 S hS q₀ s degree k u j i index out)
    (fun i => originalSobolev_canonicalCoverScalar_test_identity S hS q₀ s degree k u j i index out)
    C hC hCU

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
