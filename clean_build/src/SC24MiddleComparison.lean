import SC24TopCup
import SC24ConjugateClosed
import SC25GlobalPartition

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 SC22R1 SC22Deck Universal
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem topCellEvaluation_shuffle22 (a b : SC01.OmegaF x d n hn 2)
    (s : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topCellEvaluation x d n hn 4 (2:Fin 5) a b s (alexanderWhitneyDiagonal 4) =
      simplexIntegral x d n hn 2 (topFront (actualSmoothSingular x d n hn) (2:Fin 5) s).val
        (topFront (actualSmoothSingular x d n hn) (2:Fin 5) s).property a *
      simplexIntegral x d n hn 2 (topBack (actualSmoothSingular x d n hn) (2:Fin 5) s).val
        (topBack (actualSmoothSingular x d n hn) (2:Fin 5) s).property b := by
  have h := topCellEvaluation_shuffle x d n hn (2:Fin 5) a b s
  exact h.trans (Euclidean.original_subset_forms_shuffle_integral22 _ _
    (simplexCoefficient_smooth x d n hn 2 2 _ _ a).continuousOn
    (simplexCoefficient_smooth x d n hn 2 2 _ _ b).continuousOn)

theorem shuffleCochain_eq_cup22 (a b : SC01.OmegaF x d n hn 2) :
    shuffleCochain x d n hn (2:Fin 5) a b =
      awCup (actualSmoothSingular x d n hn) 2 2
        (absoluteIntegration x d n hn 2 a) (absoluteIntegration x d n hn 2 b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  have h0 : simplexValue (actualSmoothSingular x d n hn) 4
      (shuffleCochain x d n hn (2:Fin 5) a b) s =
        topCellEvaluation x d n hn 4 (2:Fin 5) a b s (alexanderWhitneyDiagonal 4) :=
    cochainOfValues_generator _ 4 _ s
  have h1 := absoluteIntegration_generator x d n hn 2 a
    (front (actualSmoothSingular x d n hn) 2 2 s)
  have h2 := absoluteIntegration_generator x d n hn 2 b
    (back (actualSmoothSingular x d n hn) 2 2 s)
  exact h0.trans ((topCellEvaluation_shuffle22 x d n hn a b s).trans
    ((congrArg₂ (fun u v : ℂ => u*v) h1 h2).symm.trans
      (awCup_simplex _ 2 2 _ _ s).symm))

theorem wedge_cup_coboundary22 (a b : SC01.OmegaF x d n hn 2)
    (ha : SC01.dFilled x d n hn 2 a = 0) (hb : SC01.dFilled x d n hn 2 b = 0) :
    cochainD (actualSmoothSingular x d n hn) 3 (prismCochain x d n hn (2:Fin 5) a b) =
      absoluteIntegration x d n hn 4 (filledTopWedge x d n hn (2:Fin 5) a b) -
        awCup (actualSmoothSingular x d n hn) 2 2
          (absoluteIntegration x d n hn 2 a) (absoluteIntegration x d n hn 2 b) := by
  rw [prismCochain_coboundary x d n hn (2:Fin 5) a b ha hb,shuffleCochain_eq_cup22]

theorem relative_wedge_cup_coboundary22 (a : SC01.Erel x d n hn 2)
    (b : SC01.OmegaF x d n hn 2)
    (ha : SC01.dFilled x d n hn 2 a.val = 0) (hb : SC01.dFilled x d n hn 2 b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) 3
        (relativePrismCochain x d n hn (2:Fin 5) a b) =
      relativeIntegration x d n hn 4
        (SC25.topRelative x d n hn (filledTopWedge x d n hn (2:Fin 5) a.val b)) -
      relativeAWCup (filledSmoothBoundaryPair x d n hn) 2 2
        (relativeIntegration x d n hn 2 a) (absoluteIntegration x d n hn 2 b) := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f 4)).mp
  change relativeForget _ 4 (relativeCochainD _ 3 _) = _
  rw [relativeForget_d,relativePrismCochain_forget,Preadditive.comp_sub]
  change cochainD _ 3 _ = relativeForget _ 4 (relativeIntegration x d n hn 4 _) -
    relativeForget _ 4 (relativeAWCup _ 2 2 _ _)
  have hI := relativeIntegration_forget x d n hn 4
    (SC25.topRelative x d n hn (filledTopWedge x d n hn (2:Fin 5) a.val b))
  have hC := relativeAWCup_forget (filledSmoothBoundaryPair x d n hn) 2 2
    (relativeIntegration x d n hn 2 a) (absoluteIntegration x d n hn 2 b)
  have hCF := congrArg (fun A => awCup (actualSmoothSingular x d n hn) 2 2 A
    (absoluteIntegration x d n hn 2 b)) (relativeIntegration_forget x d n hn 2 a)
  exact (wedge_cup_coboundary22 x d n hn a.val b ha hb).trans
    (congrArg₂ (fun A B => A-B) hI (hC.trans hCF)).symm

def firstPrismCochain (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) : RelativeCochain (filledSmoothBoundaryPair x d n hn) 3 :=
  relativePrismCochain x d n hn p (conjugateRelative x d n hn p.val a) b

theorem first_wedge_cup_coboundary22 (a : SC01.Erel x d n hn 2)
    (b : SC01.OmegaF x d n hn 2)
    (ha : SC01.dFilled x d n hn 2 a.val = 0) (hb : SC01.dFilled x d n hn 2 b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) 3 (firstPrismCochain x d n hn (2:Fin 5) a b) =
      relativeIntegration x d n hn 4
        (SC25.topRelative x d n hn (SC10.originalFilledFirstProduct x d n hn (2:Fin 5) a.val b)) -
      firstIntegrationCup x d n hn 2 2 a b := by
  rw [firstIntegrationCup_conjugation]
  exact relative_wedge_cup_coboundary22 x d n hn (conjugateRelative x d n hn 2 a) b
    (conjugateFilled_closed x d n hn 2 a.val ha) hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
