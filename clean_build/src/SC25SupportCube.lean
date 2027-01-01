import SC25SupportNativeHomology
import SC25SupportRestrictionMono
import SC25OrdinaryCubeReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory MeasureTheory Manifold
open scoped Simplicial Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace
open SC01 SC20Actual SC22 P013Local
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem nativeSupportComparison_degree_injective (O : Set (SC01.Filled x d n)) (k : ℕ) :
    Function.Injective ((SSetPair.chainComplexMap
      (nativeSupportComparison x d n hn O) rationalCoeff).f k).hom :=
  restrictionDegree_injective (ordinarySSetPair O) (filledSmoothSingular x d n hn) k

theorem nativeSupport_closed_of_ordinary (O : Set (SC01.Filled x d n))
    (c : ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).X 4)
    (hc : ((ordinarySSetPair O).chainComplex rationalCoeff).d 4 3
      (((SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff).f 4).hom c) = 0) :
    (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).d 4 3).hom c = 0 := by
  apply nativeSupportComparison_degree_injective x d n hn O 3
  rw [map_zero]
  have h := ConcreteCategory.congr_hom
    ((SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff).comm 4 3) c
  exact h.symm.trans hc

def supportCubeChain (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).X 4 :=
  ((SSetPair.chainComplexMap (smoothEnlargeMap x d n hn O hBO) rationalCoeff).f 4).hom
    (chartCubeChain x d n hn p b L hm)

theorem supportCubeChain_ordinary (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    ((SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff).f 4).hom
      (supportCubeChain x d n hn p b L hm O hBO) =
        (((ordinarySSetPair O).chainComplexπ rationalCoeff).f 4).hom
          (originalQChain 4 (chartCubeIntegerChain x d n hn p b L hm)) := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  have h := congrArg (fun f => (F.map f).f 4)
    (enlarged_comparison_square x d n hn O hBO)
  simp only [F.map_comp,HomologicalComplex.comp_f] at h
  have hh := ConcreteCategory.congr_hom h (chartCubeChain x d n hn p b L hm)
  change _ = ((SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff).f 4).hom
    (((AD06.relativeMap x d n hn).f 4).hom (chartCubeChain x d n hn p b L hm)) at hh
  rw [chartCubeChain_ordinary] at hh
  have hπ := SSetPair.chainComplexπ_naturality rationalCoeff (ordinaryEnlargeMap x d n hn O hBO)
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _) ≫ _ = _ at hπ
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at hπ
  have hπ' := ConcreteCategory.congr_hom (congrArg (fun f => f.f 4) hπ)
    (originalQChain 4 (chartCubeIntegerChain x d n hn p b L hm))
  exact hh.trans hπ'.symm

theorem supportCubeChain_integral (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    (nativeSupportIntegral x d n hn O 4 a.val hzero).hom
      (supportCubeChain x d n hn p b L hm O hBO) =
        ∫ y in Icc 0 1, chartCubePullback x d n hn p b L a.val y (Pi.basisFun ℝ (Fin 4)) := by
  have h := ConcreteCategory.congr_hom
    (nativeSupportIntegral_from_relative x d n hn O hBO 4 a hzero)
    (chartCubeChain x d n hn p b L hm)
  exact h.trans (chartCubeChain_integral x d n hn p b L hm a)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
