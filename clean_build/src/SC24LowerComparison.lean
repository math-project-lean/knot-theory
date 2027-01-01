import SC24LowerCup
import SC24LowerRelativePrism
import SC24LowerShuffleIntegral
import SC24ConjugateClosed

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

theorem lowerCellEvaluation_shuffle_all (l : LowerSplit)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌) :
    lowerCellEvaluation x d n hn l.degree l a b s (alexanderWhitneyDiagonal l.degree) =
      simplexIntegral x d n hn l.left (lowerFront (actualSmoothSingular x d n hn) l s).val
        (lowerFront (actualSmoothSingular x d n hn) l s).property a *
      simplexIntegral x d n hn l.right (lowerBack (actualSmoothSingular x d n hn) l s).val
        (lowerBack (actualSmoothSingular x d n hn) l s).property b := by
  exact (lowerCellEvaluation_shuffle x d n hn l a b s).trans
    (Euclidean.original_subset_forms_shuffle_integral_lower l _ _
      (simplexCoefficient_smooth x d n hn l.left l.left _ _ a).continuousOn
      (simplexCoefficient_smooth x d n hn l.right l.right _ _ b).continuousOn)

theorem lowerShuffleCochain_eq_cup (l : LowerSplit)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right) :
    lowerShuffleCochain x d n hn l a b = lowerAbsoluteCup (actualSmoothSingular x d n hn) l
      (absoluteIntegration x d n hn l.left a) (absoluteIntegration x d n hn l.right b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ l.degree
  intro s
  have h0 : simplexValue (actualSmoothSingular x d n hn) l.degree (lowerShuffleCochain x d n hn l a b) s =
      lowerCellEvaluation x d n hn l.degree l a b s (alexanderWhitneyDiagonal l.degree) :=
    cochainOfValues_generator _ l.degree _ s
  have h1 := absoluteIntegration_generator x d n hn l.left a
    (lowerFront (actualSmoothSingular x d n hn) l s)
  have h2 := absoluteIntegration_generator x d n hn l.right b
    (lowerBack (actualSmoothSingular x d n hn) l s)
  exact h0.trans ((lowerCellEvaluation_shuffle_all x d n hn l a b s).trans
    ((congrArg₂ (fun u v : ℂ => u*v) h1 h2).symm.trans
      (lowerAbsoluteCup_simplex _ l _ _ s).symm))

theorem lower_wedge_cup_coboundary (l : LowerSplit)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (ha : SC01.dFilled x d n hn l.left a = 0) (hb : SC01.dFilled x d n hn l.right b = 0) :
    cochainD (actualSmoothSingular x d n hn) l.pred (lowerPrismCochain x d n hn l a b) =
      absoluteIntegration x d n hn l.degree (filledLowerWedge x d n hn l a b) -
        lowerAbsoluteCup (actualSmoothSingular x d n hn) l
          (absoluteIntegration x d n hn l.left a) (absoluteIntegration x d n hn l.right b) := by
  rw [lowerPrismCochain_coboundary x d n hn l a b ha hb,lowerShuffleCochain_eq_cup]

theorem lower_relative_wedge_cup_coboundary (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (ha : SC01.dFilled x d n hn l.left a.val = 0) (hb : SC01.dFilled x d n hn l.right b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) l.pred
        (relativeLowerPrismCochain x d n hn l a b) =
      relativeIntegration x d n hn l.degree
        (relativeLowerWedge x d n hn l a b) -
      lowerRelativeCup (filledSmoothBoundaryPair x d n hn) l
        (relativeIntegration x d n hn l.left a) (absoluteIntegration x d n hn l.right b) := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f l.degree)).mp
  change relativeForget _ l.degree (relativeCochainD _ l.pred _) = _
  dsimp only [LowerSplit.degree]
  rw [relativeForget_d,relativeLowerPrismCochain_forget,Preadditive.comp_sub]
  change cochainD _ l.pred _ = relativeForget _ l.degree (relativeIntegration x d n hn l.degree _) -
    relativeForget _ l.degree (lowerRelativeCup _ l _ _)
  have hI := relativeIntegration_forget x d n hn l.degree
    (relativeLowerWedge x d n hn l a b)
  have hC := lowerRelativeCup_forget (filledSmoothBoundaryPair x d n hn) l
    (relativeIntegration x d n hn l.left a) (absoluteIntegration x d n hn l.right b)
  have hCF := congrArg (fun A => lowerAbsoluteCup (actualSmoothSingular x d n hn) l A
    (absoluteIntegration x d n hn l.right b)) (relativeIntegration_forget x d n hn l.left a)
  exact (lower_wedge_cup_coboundary x d n hn l a.val b ha hb).trans
    (congrArg₂ (fun A B => A-B) hI (hC.trans hCF)).symm

def firstLowerIntegrationCup (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) : RelativeCochain (filledSmoothBoundaryPair x d n hn) l.degree :=
  (lowerDegreeEq l) ▸ firstIntegrationCup x d n hn l.left l.right a b

theorem firstLowerIntegrationCup_conjugation (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) :
    firstLowerIntegrationCup x d n hn l a b = lowerRelativeCup (filledSmoothBoundaryPair x d n hn) l
      (relativeIntegration x d n hn l.left (conjugateRelative x d n hn l.left a))
      (absoluteIntegration x d n hn l.right b) := by
  cases l
  · exact firstIntegrationCup_conjugation x d n hn 0 1 a b
  · exact firstIntegrationCup_conjugation x d n hn 1 0 a b
  · exact firstIntegrationCup_conjugation x d n hn 0 2 a b
  · exact firstIntegrationCup_conjugation x d n hn 1 1 a b
  · exact firstIntegrationCup_conjugation x d n hn 2 0 a b
  · exact firstIntegrationCup_conjugation x d n hn 0 3 a b
  · exact firstIntegrationCup_conjugation x d n hn 1 2 a b
  · exact firstIntegrationCup_conjugation x d n hn 2 1 a b
  · exact firstIntegrationCup_conjugation x d n hn 3 0 a b

def firstLowerPrismCochain (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) l.pred :=
  relativeLowerPrismCochain x d n hn l (conjugateRelative x d n hn l.left a) b

theorem lower_first_wedge_cup_coboundary (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (ha : SC01.dFilled x d n hn l.left a.val = 0) (hb : SC01.dFilled x d n hn l.right b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) l.pred (firstLowerPrismCochain x d n hn l a b) =
      relativeIntegration x d n hn l.degree
        (relativeLowerWedge x d n hn l (conjugateRelative x d n hn l.left a) b) -
      firstLowerIntegrationCup x d n hn l a b := by
  rw [firstLowerIntegrationCup_conjugation]
  exact lower_relative_wedge_cup_coboundary x d n hn l (conjugateRelative x d n hn l.left a) b
    (conjugateFilled_closed x d n hn l.left a.val ha) hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
