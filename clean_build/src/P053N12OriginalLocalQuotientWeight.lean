import P053E29OriginalLocalQuotientAtlas
import GG39bBoundaryDescent
import I13OriginalGlobalTransport
/-! Exact scalar descent for the original local finite-cover atlas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientWeight
open P043LocalQuotientAtlas NativePositiveWeights
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  {X : Type u} [TopologicalSpace X] (D : CoverData I C base X)
  (f : M → ℝ)

def value : X → ℝ := GG39bBoundaryDescent.descend D.projection D.projection_surjective f

theorem value_readback (hi : ∀ k p, f (base k p)=f p) (p : M) :
    value I C base D f (D.projection p)=f p := by
  apply GG39bBoundaryDescent.descend_readback
  intro a b hab
  obtain ⟨k,hk⟩ := (D.global_fibres a b).mp hab
  rw [←hk,hi]

def weight (hp : ∀ p, 0<f p) (hs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hi : ∀ k p, f (base k p)=f p) : BaseWeight (atlas I C base D) where
  val := value I C base D f
  pos p := by
    obtain ⟨q,rfl⟩ := D.projection_surjective p
    rw [value_readback I C base D f hi]
    exact hp q
  smooth i := by
    have he : (fun z => value I C base D f ((atlas I C base D).projection i z))=
        fun z => f ((C i).symm z) := funext (fun z => value_readback I C base D f hi _)
    rw [he]
    exact contMDiffOn_iff_contDiffOn.mp (hs.comp_contMDiffOn (C i).symm.contMDiffOn)

theorem weight_readback (hp : ∀ p, 0<f p) (hs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hi : ∀ k p, f (base k p)=f p) (p : M) :
    (weight I C base D f hp hs hi).val (D.projection p)=f p :=
  value_readback I C base D f hi p

#print axioms weight
#print axioms weight_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientWeight
