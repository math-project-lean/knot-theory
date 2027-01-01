import P053E29OriginalQuotientAtlas
import GG39bBoundaryDescent
import I13OriginalGlobalTransport
/-! Descend a genuine positive smooth invariant scalar through its exact
finite physical projection. Smoothness is on the full native uniformizer,
including its fixed locus. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientWeight
open P043RotationQuotientAtlas NativePositiveWeights
variable {M : Type} [TopologicalSpace M] {m n : ℕ} (D : LinearCover M m n)
  (f : NativeE m → ℝ)

def value : M → ℝ := GG39bBoundaryDescent.descend D.projection D.covers f

theorem value_readback (h : ∀ k z, f (D.deck k z)=f z) (z : NativeE m) :
    value D f (D.projection z)=f z := by
  apply GG39bBoundaryDescent.descend_readback
  intro p q hpq
  obtain ⟨k,hk⟩ := (D.fibres p q).mp hpq
  rw [←hk,h]

def weight (hp : ∀ z, 0<f z) (hs : ContDiff ℝ ∞ f)
    (hi : ∀ k z, f (D.deck k z)=f z) : BaseWeight (atlas D) where
  val := value D f
  pos p := by
    obtain ⟨z,rfl⟩ := D.covers p
    rw [value_readback D f hi]
    exact hp z
  smooth i := by
    have he : (fun z => value D f ((atlas D).projection i z))=f :=
      funext (value_readback D f hi)
    rw [he]
    exact hs.contDiffOn

theorem weight_readback (hp : ∀ z, 0<f z) (hs : ContDiff ℝ ∞ f)
    (hi : ∀ k z, f (D.deck k z)=f z) (z : NativeE m) :
    (weight D f hp hs hi).val (D.projection z)=f z :=
  value_readback D f hi z

#print axioms weight
#print axioms weight_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientWeight
