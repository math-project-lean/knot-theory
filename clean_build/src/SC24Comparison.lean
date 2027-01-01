import SC24MiddleComparison
import SC24ShuffleAllIntegral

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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem topCellEvaluation_shuffle_all (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topCellEvaluation x d n hn 4 p a b s (alexanderWhitneyDiagonal 4) =
      simplexIntegral x d n hn p.val (topFront (actualSmoothSingular x d n hn) p s).val
        (topFront (actualSmoothSingular x d n hn) p s).property a *
      simplexIntegral x d n hn (4-p.val) (topBack (actualSmoothSingular x d n hn) p s).val
        (topBack (actualSmoothSingular x d n hn) p s).property b := by
  exact (topCellEvaluation_shuffle x d n hn p a b s).trans
    (Euclidean.original_subset_forms_shuffle_integral_all p _ _
      (simplexCoefficient_smooth x d n hn p.val p.val _ _ a).continuousOn
      (simplexCoefficient_smooth x d n hn (4-p.val) (4-p.val) _ _ b).continuousOn)

theorem shuffleCochain_eq_cup (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val)) :
    shuffleCochain x d n hn p a b = topAbsoluteCup (actualSmoothSingular x d n hn) p
      (absoluteIntegration x d n hn p.val a) (absoluteIntegration x d n hn (4-p.val) b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  have h0 : simplexValue (actualSmoothSingular x d n hn) 4 (shuffleCochain x d n hn p a b) s =
      topCellEvaluation x d n hn 4 p a b s (alexanderWhitneyDiagonal 4) :=
    cochainOfValues_generator _ 4 _ s
  have h1 := absoluteIntegration_generator x d n hn p.val a
    (topFront (actualSmoothSingular x d n hn) p s)
  have h2 := absoluteIntegration_generator x d n hn (4-p.val) b
    (topBack (actualSmoothSingular x d n hn) p s)
  exact h0.trans ((topCellEvaluation_shuffle_all x d n hn p a b s).trans
    ((congrArg₂ (fun u v : ℂ => u*v) h1 h2).symm.trans
      (topAbsoluteCup_simplex _ p _ _ s).symm))

theorem wedge_cup_coboundary (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : SC01.dFilled x d n hn p.val a = 0) (hb : SC01.dFilled x d n hn (4-p.val) b = 0) :
    cochainD (actualSmoothSingular x d n hn) 3 (prismCochain x d n hn p a b) =
      absoluteIntegration x d n hn 4 (filledTopWedge x d n hn p a b) -
        topAbsoluteCup (actualSmoothSingular x d n hn) p
          (absoluteIntegration x d n hn p.val a) (absoluteIntegration x d n hn (4-p.val) b) := by
  rw [prismCochain_coboundary x d n hn p a b ha hb,shuffleCochain_eq_cup]

theorem relative_wedge_cup_coboundary (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : SC01.dFilled x d n hn p.val a.val = 0) (hb : SC01.dFilled x d n hn (4-p.val) b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) 3
        (relativePrismCochain x d n hn p a b) =
      relativeIntegration x d n hn 4
        (SC25.topRelative x d n hn (filledTopWedge x d n hn p a.val b)) -
      topRelativeCup (filledSmoothBoundaryPair x d n hn) p
        (relativeIntegration x d n hn p.val a) (absoluteIntegration x d n hn (4-p.val) b) := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f 4)).mp
  change relativeForget _ 4 (relativeCochainD _ 3 _) = _
  rw [relativeForget_d,relativePrismCochain_forget,Preadditive.comp_sub]
  change cochainD _ 3 _ = relativeForget _ 4 (relativeIntegration x d n hn 4 _) -
    relativeForget _ 4 (topRelativeCup _ p _ _)
  have hI := relativeIntegration_forget x d n hn 4
    (SC25.topRelative x d n hn (filledTopWedge x d n hn p a.val b))
  have hC := topRelativeCup_forget (filledSmoothBoundaryPair x d n hn) p
    (relativeIntegration x d n hn p.val a) (absoluteIntegration x d n hn (4-p.val) b)
  have hCF := congrArg (fun A => topAbsoluteCup (actualSmoothSingular x d n hn) p A
    (absoluteIntegration x d n hn (4-p.val) b)) (relativeIntegration_forget x d n hn p.val a)
  exact (wedge_cup_coboundary x d n hn p a.val b ha hb).trans
    (congrArg₂ (fun A B => A-B) hI (hC.trans hCF)).symm

def firstTopIntegrationCup (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) : RelativeCochain (filledSmoothBoundaryPair x d n hn) 4 :=
  (topDegreeEq p) ▸ firstIntegrationCup x d n hn p.val (4-p.val) a b

theorem firstTopIntegrationCup_conjugation (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) :
    firstTopIntegrationCup x d n hn p a b = topRelativeCup (filledSmoothBoundaryPair x d n hn) p
      (relativeIntegration x d n hn p.val (conjugateRelative x d n hn p.val a))
      (absoluteIntegration x d n hn (4-p.val) b) := by
  fin_cases p
  · exact firstIntegrationCup_conjugation x d n hn 0 4 a b
  · exact firstIntegrationCup_conjugation x d n hn 1 3 a b
  · exact firstIntegrationCup_conjugation x d n hn 2 2 a b
  · exact firstIntegrationCup_conjugation x d n hn 3 1 a b
  · exact firstIntegrationCup_conjugation x d n hn 4 0 a b

theorem first_wedge_cup_coboundary (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : SC01.dFilled x d n hn p.val a.val = 0) (hb : SC01.dFilled x d n hn (4-p.val) b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) 3 (firstPrismCochain x d n hn p a b) =
      relativeIntegration x d n hn 4
        (SC25.topRelative x d n hn (SC10.originalFilledFirstProduct x d n hn p a.val b)) -
      firstTopIntegrationCup x d n hn p a b := by
  rw [firstTopIntegrationCup_conjugation]
  exact relative_wedge_cup_coboundary x d n hn p (conjugateRelative x d n hn p.val a) b
    (conjugateFilled_closed x d n hn p.val a.val ha) hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
