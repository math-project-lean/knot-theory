import SC24FullComparison
import SC24ActualConsumers

universe uRaw36

/-! Frozen original SC24 constructor: literal AW cup, the fixed universal
ordered affine prism, and closed-input de Rham wedge/cup coboundaries in EVERY
nonnegative source degree. The relative-left/absolute-right product and FIRST
conjugation use the original native forms and original integration maps.
The actual outgoing DG07/OX07 applications retain their own source carriers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC01 SC20Actual SC22 SC24
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance sc24RelativeGroups : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance sc24RelativeMods : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance sc24ClosedTopology : TopologicalSpace (OX07.originalClosedX x d n raw) :=
  Geometry.GP02.quotientTopology x d raw.completion

/-- The binding original SC24 data. All maps and correction cochains are the
fixed constructions named in the fields, rather than supplied conclusions. -/
structure SC24Data : Prop where
  actualAW : ∀ (S : SSet.{0}) (p q : ℕ) (A : Cochain S p) (B : Cochain S q)
      (s : S _⦋p+q⦌),
    simplexValue S (p+q) (awCup S p q A B) s =
      simplexValue S p A (front S p q s) * simplexValue S q B (back S p q s)
  universalAffinePrism : ∀ (S : SSet.{0}) (k : ℕ) (s : S _⦋k⦌),
    (prismOperator S k).hom (chainGenerator S k s) =
      realizedChain S k (k+1) s (Universal.prism k)
  affinePrismBoundary4 : ∀ (S : SSet.{0}),
    prismOperator S 4 ≫ ((productSSet S).chainComplex rationalCoeff).d 5 4 =
      diagonalOperator S 4 - shuffleOperator S 4 -
        (S.chainComplex rationalCoeff).d 4 3 ≫ prismOperator S 3
  closedWedgeCup : ∀ (p q : ℕ) (a : OmegaF x d n hn p) (b : OmegaF x d n hn q)
      (ha : dFilled x d n hn p a = 0) (hb : dFilled x d n hn q b = 0),
    ((actualSmoothSingular x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
        fullAbsolutePrimitive x d n hn raw p q a b ha hb =
      absoluteIntegration x d n hn (p+q) (filledFullWedge x d n hn p q a b) -
        awCup (actualSmoothSingular x d n hn) p q
          (absoluteIntegration x d n hn p a) (absoluteIntegration x d n hn q b)
  relativeUnderlying : ∀ (p q : ℕ) (a : Erel x d n hn p) (b : OmegaF x d n hn q),
    (relativeFullWedge x d n hn p q a b).val = filledFullWedge x d n hn p q a.val b
  relativeClosedWedgeCup : ∀ (p q : ℕ) (a : Erel x d n hn p) (b : OmegaF x d n hn q)
      (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0),
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
        fullRelativePrimitive x d n hn raw p q a b ha hb =
      relativeIntegration x d n hn (p+q) (relativeFullWedge x d n hn p q a b) -
        relativeAWCup (filledSmoothBoundaryPair x d n hn) p q
          (relativeIntegration x d n hn p a) (absoluteIntegration x d n hn q b)
  firstClosedWedgeCup : ∀ (p q : ℕ) (a : Erel x d n hn p) (b : OmegaF x d n hn q)
      (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0),
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
        fullFirstPrimitive x d n hn raw p q a b ha hb =
      relativeIntegration x d n hn (p+q) (firstFullWedge x d n hn p q a b) -
        firstIntegrationCup x d n hn p q a b
  originalFirstTopProduct : ∀ (p : Fin 5) (a : Erel x d n hn p.val)
      (b : OmegaF x d n hn (4-p.val)),
    Eq.mp (congrArg (fun k => OmegaF x d n hn k) (topDegreeEq p))
        (firstFullWedge x d n hn p.val (4-p.val) a b).val =
      SC10.originalFilledFirstProduct x d n hn p a.val b
  designatedDG07 : ∀ (u : Cochain (productSSet (DG07.originalDoubleSSet x d n hn)) 4)
      (hu : cochainD (productSSet (DG07.originalDoubleSSet x d n hn)) 4 u = 0),
    u.hom ((diagonalOperator (DG07.originalDoubleSSet x d n hn) 4).hom
        (DG07.originalFundamentalChain x d n hn)) =
      u.hom ((shuffleOperator (DG07.originalDoubleSSet x d n hn) 4).hom
        (DG07.originalFundamentalChain x d n hn))
  designatedOX07 : ∀ (N : NativeAtlasData (OX07.originalClosedX x d n raw)),
    prismOperator (OX07.originalNativeComplex x d n raw N) 4 ≫
        ((productSSet (OX07.originalNativeComplex x d n raw N)).chainComplex rationalCoeff).d 5 4 =
      diagonalOperator (OX07.originalNativeComplex x d n raw N) 4 -
        shuffleOperator (OX07.originalNativeComplex x d n raw N) 4 -
        ((OX07.originalNativeComplex x d n raw N).chainComplex rationalCoeff).d 4 3 ≫
          prismOperator (OX07.originalNativeComplex x d n raw N) 3
  designatedOX07Admissibility : ∀ (N : NativeAtlasData (OX07.originalClosedX x d n raw))
      (m k : ℕ) (s : (OX07.originalNativeComplex x d n raw N) _⦋m⦌)
      (c : Universal.Cell) (hc : Universal.Valid m k c),
    NativeProductAdmissible N k
      (Universal.realizeCell (OX07.originalNativeComplex x d n raw N) m k s c hc false).val
      (Universal.realizeCell (OX07.originalNativeComplex x d n raw N) m k s c hc true).val
  designatedOX07Real : ∀ (N : NativeAtlasData (OX07.originalClosedX x d n raw)) (p q : ℕ)
      (a : (OX07.originalNativeComplex x d n raw N) _⦋p⦌ → ℝ)
      (b : (OX07.originalNativeComplex x d n raw N) _⦋q⦌ → ℝ)
      (s : (OX07.originalNativeComplex x d n raw N) _⦋p+q⦌),
    simplexValue (OX07.originalNativeComplex x d n raw N) (p+q)
      (awCup (OX07.originalNativeComplex x d n raw N) p q
        (conjugateCochain (OX07.originalNativeComplex x d n raw N) p
          (cochainOfValues _ p (fun t => (a t : ℂ))))
        (cochainOfValues _ q (fun t => (b t : ℂ)))) s =
      ((a (front (OX07.originalNativeComplex x d n raw N) p q s) *
        b (back (OX07.originalNativeComplex x d n raw N) p q s) : ℝ) : ℂ)

/-- No new source hypothesis is accepted by this constructor. -/
theorem actualSC24 : SC24Data x d n hn raw where
  actualAW := awCup_simplex
  universalAffinePrism := fun S k s => operatorOfValues_generator S k _ _ s
  affinePrismBoundary4 := prismOperator_boundary4
  closedWedgeCup := full_wedge_cup_coboundary x d n hn raw
  relativeUnderlying := relativeFullWedge_underlying x d n hn
  relativeClosedWedgeCup := full_relative_wedge_cup_coboundary x d n hn raw
  firstClosedWedgeCup := full_first_wedge_cup_coboundary x d n hn raw
  originalFirstTopProduct := firstFullWedge_original x d n hn
  designatedDG07 := DG07.actualSC24_diagonal_evaluation x d n hn
  designatedOX07 := OX07.actualSC24_product_prism x d n raw
  designatedOX07Admissibility := OX07.actualSC24_product_chart_lifts x d n raw
  designatedOX07Real := OX07.actualSC24_first_real x d n raw

end KnotHolonomy.ContractRevision20261117.SourceForward0306
