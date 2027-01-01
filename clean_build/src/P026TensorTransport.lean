import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Topology.Algebra.Module.Alternating.Topology

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction

universe u v w z
variable {dim q : ℕ}
variable {V : Type v} {W : Type w} {Z : Type z}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The true base differential acts inversely in every covariant slot,
and the actual fibre comparison acts once in the value. -/
def orderedTransport (q : ℕ) (f : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) : NativeOrdered dim q V ≃L[ℝ] NativeOrdered dim q W :=
  (ContinuousLinearEquiv.continuousMultilinearMapCongrLeft V
    (fun _ : Fin q => f.symm)).trans
    (e.continuousMultilinearMapCongrRight (fun _ : Fin q => NativeE dim))

theorem orderedTransport_apply (f : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) (T : NativeOrdered dim q V) (v : Fin q → NativeE dim) :
    orderedTransport q f e T v = e (T (fun j => f.symm (v j))) := rfl

theorem orderedTransport_identity (T : NativeOrdered dim q V) :
    orderedTransport q (ContinuousLinearEquiv.refl ℝ (NativeE dim))
      (ContinuousLinearEquiv.refl ℝ V) T = T := by
  ext v
  rfl

theorem orderedTransport_comp (f g : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) (h : W ≃L[ℝ] Z) (T : NativeOrdered dim q V) :
    orderedTransport q g h (orderedTransport q f e T) =
      orderedTransport q (f.trans g) (e.trans h) T := by
  ext v
  rfl

theorem orderedTransport_inverse (f : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) (T : NativeOrdered dim q V) :
    orderedTransport q f.symm e.symm (orderedTransport q f e T) = T := by
  ext v
  simp only [orderedTransport_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The alternating tensor uses the same differential in every argument.
Alternation is preserved by composition, not supplied as a hypothesis. -/
def alternatingTransport (q : ℕ) (f : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) : NativeAlternating dim q V →L[ℝ] NativeAlternating dim q W :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (NativeE dim) V W (Fin q)
    e.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM f.symm.toContinuousLinearMap)

theorem alternatingTransport_apply (f : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) (T : NativeAlternating dim q V) (v : Fin q → NativeE dim) :
    alternatingTransport q f e T v = e (T (fun j => f.symm (v j))) := rfl

theorem alternatingTransport_identity (T : NativeAlternating dim q V) :
    alternatingTransport q (ContinuousLinearEquiv.refl ℝ (NativeE dim))
      (ContinuousLinearEquiv.refl ℝ V) T = T := by
  ext v
  rfl

theorem alternatingTransport_comp (f g : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) (h : W ≃L[ℝ] Z) (T : NativeAlternating dim q V) :
    alternatingTransport q g h (alternatingTransport q f e T) =
      alternatingTransport q (f.trans g) (e.trans h) T := by
  ext v
  rfl

theorem alternatingTransport_inverse (f : NativeE dim ≃L[ℝ] NativeE dim)
    (e : V ≃L[ℝ] W) (T : NativeAlternating dim q V) :
    alternatingTransport q f.symm e.symm (alternatingTransport q f e T) = T := by
  ext v
  simp only [alternatingTransport_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.symm_apply_apply]

section Atlas
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)] (B : NativeAdjointData A F)

/-- Canonical ordered tensor transport on the literal supplied atlas.
This constructor is an internal dependency of the actual GG29 application. -/
def orderedData (q : ℕ) : NativeOrderedTensorData A F B q where
  deck i k x := (orderedTransport q (A.deckDerivative i k x) (B.deck i k)).toContinuousLinearMap
  overlap a x := (orderedTransport q (A.derivative a x) (B.transition a x)).toContinuousLinearMap
  deck_apply _ _ _ _ _ _ := rfl
  overlap_apply _ _ _ _ _ := rfl

def alternatingData (q : ℕ) : NativeAlternatingTensorData A F B q where
  deck i k x := alternatingTransport q (A.deckDerivative i k x) (B.deck i k)
  overlap a x := alternatingTransport q (A.derivative a x) (B.transition a x)
  deck_apply _ _ _ _ _ _ := rfl
  overlap_apply _ _ _ _ _ := rfl

end Atlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
