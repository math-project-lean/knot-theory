import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC24

universe uRaw36

/-! Designated receiver applications of the completed original constructor,
using the original double fundamental class and original GP02 closed-X
native complex literally. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual SC22 SC24
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
include hn raw
local instance sc24CallsClosedTopology : TopologicalSpace (OX07.originalClosedX x d n raw) :=
  Geometry.GP02.quotientTopology x d raw.completion

/-- The DG07 call consumes the completed SC24 constructor and the SAME
original normalized PD11 class represented by its fixed homology section. -/
theorem DG07.consumeActualSC24
    (u : Cochain (productSSet (originalDoubleSSet x d n hn)) 4)
    (hu : cochainD (productSSet (originalDoubleSSet x d n hn)) 4 u = 0) :
    u.hom ((diagonalOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn)) =
      u.hom ((shuffleOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn)) :=
  (actualSC24 x d n hn raw).designatedDG07 u hu

/-- The OX07 call retains the literal closed attachment and its supplied
original A4 quotient-native atlas. -/
theorem OX07.consumeActualSC24 (N : NativeAtlasData (originalClosedX x d n raw)) :
    prismOperator (originalNativeComplex x d n raw N) 4 ≫
        ((productSSet (originalNativeComplex x d n raw N)).chainComplex rationalCoeff).d 5 4 =
      diagonalOperator (originalNativeComplex x d n raw N) 4 -
        shuffleOperator (originalNativeComplex x d n raw N) 4 -
        ((originalNativeComplex x d n raw N).chainComplex rationalCoeff).d 4 3 ≫
          prismOperator (originalNativeComplex x d n raw N) 3 :=
  (actualSC24 x d n hn raw).designatedOX07 N

theorem OX07.consumeActualSC24_admissible (N : NativeAtlasData (originalClosedX x d n raw))
    (m k : ℕ) (s : (originalNativeComplex x d n raw N) _⦋m⦌)
    (c : Universal.Cell) (hc : Universal.Valid m k c) :
    NativeProductAdmissible N k
      (Universal.realizeCell (originalNativeComplex x d n raw N) m k s c hc false).val
      (Universal.realizeCell (originalNativeComplex x d n raw N) m k s c hc true).val :=
  (actualSC24 x d n hn raw).designatedOX07Admissibility N m k s c hc

theorem OX07.consumeActualSC24_first_real (N : NativeAtlasData (originalClosedX x d n raw))
    (p q : ℕ) (a : (originalNativeComplex x d n raw N) _⦋p⦌ → ℝ)
    (b : (originalNativeComplex x d n raw N) _⦋q⦌ → ℝ)
    (s : (originalNativeComplex x d n raw N) _⦋p+q⦌) :
    simplexValue (originalNativeComplex x d n raw N) (p+q)
      (awCup (originalNativeComplex x d n raw N) p q
        (conjugateCochain (originalNativeComplex x d n raw N) p
          (cochainOfValues _ p (fun t => (a t : ℂ))))
        (cochainOfValues _ q (fun t => (b t : ℂ)))) s =
      ((a (front (originalNativeComplex x d n raw N) p q s) *
        b (back (originalNativeComplex x d n raw N) p q s) : ℝ) : ℂ) :=
  (actualSC24 x d n hn raw).designatedOX07Real N p q a b s

end KnotHolonomy.ContractRevision20261117.SourceForward0306
