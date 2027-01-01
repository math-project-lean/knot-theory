import SC24ActualPrismOperator
import SC24NativeProductAdmissibility
import SC24ShuffleAllIntegral
import SC25TopEvaluation

universe uRaw36

/-! Literal outgoing SC24 applications.  DG07 uses the same original PD11
fundamental class.  OX07 uses the actual GP02 closed attachment and the original
A4 native atlas.  These declarations provide the SC24 input to the receiving
constructors; they do not redefine the unprovided OX04--06 output objects. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual SC24
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

namespace DG07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev originalDoubleSSet : SSet.{0} := TopCat.toSSet.obj (DG01.doubleTop x d n hn)
abbrev originalDoubleChains := (originalDoubleSSet x d n hn).chainComplex rationalCoeff

def originalFundamentalCycle : (originalDoubleChains x d n hn).cycles 4 :=
  (PD12.rationalDegreeSplit (originalDoubleChains x d n hn) 4).homologySection
    (PD11.originalDoubleFundamentalClass x d n hn)

theorem originalFundamentalCycle_class :
    ((originalDoubleChains x d n hn).homologyπ 4).hom
      (originalFundamentalCycle x d n hn) = PD11.originalDoubleFundamentalClass x d n hn :=
  LinearMap.congr_fun
    (PD12.rationalDegreeSplit (originalDoubleChains x d n hn) 4).homology_right
    (PD11.originalDoubleFundamentalClass x d n hn)

def originalFundamentalChain : (originalDoubleChains x d n hn).X 4 :=
  ((originalDoubleChains x d n hn).iCycles 4).hom (originalFundamentalCycle x d n hn)

theorem originalFundamentalChain_closed :
    ((originalDoubleChains x d n hn).d 4 3).hom (originalFundamentalChain x d n hn) = 0 :=
  ConcreteCategory.congr_hom ((originalDoubleChains x d n hn).iCycles_d 4 3)
    (originalFundamentalCycle x d n hn)

/-- The original normalized class, not a freely supplied common chain. -/
theorem actualSC24_diagonal_prism :
    (diagonalOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn) -
      (shuffleOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn) =
      (((productSSet (originalDoubleSSet x d n hn)).chainComplex rationalCoeff).d 5 4).hom
        ((prismOperator (originalDoubleSSet x d n hn) 4).hom
          (originalFundamentalChain x d n hn)) :=
  prismOperator_on_cycle4 _ _ (originalFundamentalChain_closed x d n hn)

/-- Scalar Kronecker evaluation of the designated SC24 boundary comparison.
The only cochain hypothesis is its ordinary cocycle equation. -/
theorem actualSC24_diagonal_evaluation
    (u : Cochain (productSSet (originalDoubleSSet x d n hn)) 4)
    (hu : cochainD (productSSet (originalDoubleSSet x d n hn)) 4 u = 0) :
    u.hom ((diagonalOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn)) =
      u.hom ((shuffleOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn)) := by
  apply sub_eq_zero.mp
  rw [← map_sub,actualSC24_diagonal_prism x d n hn]
  exact ConcreteCategory.congr_hom hu _

end DG07

namespace OX07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

abbrev originalClosedX := KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d raw.completion
local instance : TopologicalSpace (originalClosedX x d n raw) :=
  Geometry.GP02.quotientTopology x d raw.completion
variable (N : NativeAtlasData (originalClosedX x d n raw))

/-- The original native admissible singular complex on the SAME GP02 carrier. -/
abbrev originalNativeComplex : SSet.{0} := nativeSSet N

/-- Literal affine product-prism chain homotopy at the actual closed-X call site. -/
theorem actualSC24_product_prism :
    prismOperator (originalNativeComplex x d n raw N) 4 ≫
        ((productSSet (originalNativeComplex x d n raw N)).chainComplex rationalCoeff).d 5 4 =
      diagonalOperator (originalNativeComplex x d n raw N) 4 -
        shuffleOperator (originalNativeComplex x d n raw N) 4 -
        ((originalNativeComplex x d n raw N).chainComplex rationalCoeff).d 4 3 ≫
          prismOperator (originalNativeComplex x d n raw N) 3 :=
  prismOperator_boundary4 _

/-- Every cell occurring in the prism has simultaneous ORIGINAL native lifts. -/
theorem actualSC24_product_chart_lifts (m k : ℕ)
    (s : (originalNativeComplex x d n raw N) _⦋m⦌)
    (c : Universal.Cell) (hc : Universal.Valid m k c) :
    NativeProductAdmissible N k
      (Universal.realizeCell (originalNativeComplex x d n raw N) m k s c hc false).val
      (Universal.realizeCell (originalNativeComplex x d n raw N) m k s c hc true).val :=
  native_cell_product_admissible N m k s c hc

/-- Local coefficient comparison consumed after the original native lift.
The inputs are arbitrary actual smooth coefficient readbacks on the closed
simplex, so this introduces no desired integration/cup identity as a premise. -/
theorem actualSC24_local_product (p : Fin 5)
    (a : IF01.Coordinates p.val → (IF01.Coordinates p.val) [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : IF01.Coordinates (4-p.val) →
      (IF01.Coordinates (4-p.val)) [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex p.val))
    (hb : ContinuousOn b (IF01.coordinateSimplex (4-p.val))) :
    (((Universal.subsets 4).filter (fun A => A.length = p.val)).map
      (fun A => Universal.shuffleSign A •
        SC22R1.coefficientIntegral 4 (Euclidean.pathTopForm p a b A))).sum =
      SC22R1.coefficientIntegral p.val a * SC22R1.coefficientIntegral (4-p.val) b :=
  Euclidean.original_subset_forms_shuffle_integral_all p a b ha hb

/-- FIRST conjugation is retained literally; real coefficients introduce no
extra factor. -/
theorem actualSC24_first_real (p q : ℕ)
    (a : (originalNativeComplex x d n raw N) _⦋p⦌ → ℝ)
    (b : (originalNativeComplex x d n raw N) _⦋q⦌ → ℝ)
    (s : (originalNativeComplex x d n raw N) _⦋p+q⦌) :
    simplexValue (originalNativeComplex x d n raw N) (p+q)
      (awCup (originalNativeComplex x d n raw N) p q
        (SC22.conjugateCochain (originalNativeComplex x d n raw N) p
          (SC22.cochainOfValues _ p (fun t => (a t : ℂ))))
        (SC22.cochainOfValues _ q (fun t => (b t : ℂ)))) s =
      ((a (front (originalNativeComplex x d n raw N) p q s) *
        b (back (originalNativeComplex x d n raw N) p q s) : ℝ) : ℂ) := by
  rw [awCup_simplex,simplexValue_conjugate]
  have hca : simplexValue (originalNativeComplex x d n raw N) p
      (SC22.cochainOfValues _ p (fun t => (a t : ℂ)))
      (front (originalNativeComplex x d n raw N) p q s) =
      (a (front (originalNativeComplex x d n raw N) p q s) : ℂ) :=
    SC22.cochainOfValues_generator _ _ _ _
  have hcb : simplexValue (originalNativeComplex x d n raw N) q
      (SC22.cochainOfValues _ q (fun t => (b t : ℂ)))
      (back (originalNativeComplex x d n raw N) p q s) =
      (b (back (originalNativeComplex x d n raw N) p q s) : ℂ) :=
    SC22.cochainOfValues_generator _ _ _ _
  rw [hca,hcb]
  simp

end OX07
end KnotHolonomy.ContractRevision20261117.SourceForward0306
