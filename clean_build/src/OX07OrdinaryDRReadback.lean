import OX07PairIntegration
import OX07CochainExtension

/-! The exact OX04 receiving output: actual ordinary closed representatives
and their actual cone primitives for the original native simplex integration.
The desired wedge/cup or scalar-pairing conclusion is absent from the input.
Correcting by the extended primitive proves exact restriction, rather than
requiring it as an additional global supplier theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC20Actual SC22
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (I : OX04Input N)

/-- These are specifically the OX04 mapping-cone DR outputs on the literal
ordinary/native inclusion.  The degree-zero clause is the degree-zero
cohomology equality (there is no artificial degree-minus-one cochain). -/
structure OX04DRInput where
  ordinaryRepresentative : ∀ k (a : InvariantForm N k), Closed N a →
    Cochain (ordinarySSet (M := M)) k
  ordinaryRepresentative_closed : ∀ k a ha,
    cochainD _ k (ordinaryRepresentative k a ha) = 0
  degreeZero_readback : ∀ (a : InvariantForm N 0) (ha : Closed N a),
    cochainPullback (nativeInclusion N) 0 (ordinaryRepresentative 0 a ha) = integration N I 0 a
  conePrimitive : ∀ k (a : InvariantForm N (k+1)), Closed N a → Cochain (nativeSSet N) k
  conePrimitive_boundary : ∀ k a ha,
    cochainD (nativeSSet N) k (conePrimitive k a ha) =
      integration N I (k+1) a -
        cochainPullback (nativeInclusion N) (k+1) (ordinaryRepresentative (k+1) a ha)

variable (D : OX04DRInput N I)

def ordinaryDRCochain (k : ℕ) : (a : InvariantForm N k) → Closed N a →
    Cochain (ordinarySSet (M := M)) k :=
  match k with
  | 0 => fun a ha => D.ordinaryRepresentative 0 a ha
  | k+1 => fun a ha => correctedOrdinaryCochain N k
      (D.ordinaryRepresentative (k+1) a ha) (D.conePrimitive k a ha)

theorem ordinaryDRCochain_closed (k : ℕ) (a : InvariantForm N k) (ha : Closed N a) :
    cochainD _ k (ordinaryDRCochain N I D k a ha) = 0 := by
  cases k with
  | zero => exact D.ordinaryRepresentative_closed 0 a ha
  | succ k =>
    exact correctedOrdinaryCochain_closed N k _
      (D.ordinaryRepresentative_closed (k+1) a ha) _

theorem ordinaryDRCochain_restrict (k : ℕ) (a : InvariantForm N k) (ha : Closed N a) :
    cochainPullback (nativeInclusion N) k (ordinaryDRCochain N I D k a ha) =
      integration N I k a := by
  cases k with
  | zero => exact D.degreeZero_readback a ha
  | succ k => exact correctedOrdinaryCochain_restrict N k _ _ _ (D.conePrimitive_boundary k a ha)

theorem ordinaryDRCochain_same_class (k : ℕ) (a : InvariantForm N (k+1)) (ha : Closed N a) :
    ordinaryDRCochain N I D (k+1) a ha - D.ordinaryRepresentative (k+1) a ha =
      cochainD _ k (extendCochain N k (D.conePrimitive k a ha)) := by
  change (_ + _) - _ = _
  abel

theorem ordinary_topCup_restrict (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (ha : Closed N a) (hb : Closed N b) :
    cochainPullback (nativeInclusion N) 4
      (topAbsoluteCup (ordinarySSet (M := M)) p
        (ordinaryDRCochain N I D p.val a ha) (ordinaryDRCochain N I D (4-p.val) b hb)) =
      topAbsoluteCup (nativeSSet N) p (integration N I p.val a) (integration N I (4-p.val) b) := by
  rw [topCup_restrict,ordinaryDRCochain_restrict,ordinaryDRCochain_restrict]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
