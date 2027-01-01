import P043RotationQuotientProper
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01

/-! Native quotient cores from smooth compact equivariant ordered fields.
The finite action is part of the original section condition; it is proved
from the existing signed native core by P043RotationNativeSigned. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas

universe u
variable {M : Type} [TopologicalSpace M] {m n : ℕ} (D : LinearCover M m n)
  (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (B : NativeAdjointData (atlas D) (fun _=>V))
  {q : ℕ} (R : NativeOrderedTensorData (atlas D) (fun _=>V) B q)

abbrev OrderedCore := NativeCompactCore.Core (atlas D)
  (fun _=>NativeOrdered m q V) R.toNativeLinearTransport

def ofField (f : NativeE m → NativeOrdered m q V) (hf : ContDiff ℝ ∞ f)
    (K : Set (NativeE m)) (hK : IsCompact K) (hzero : ∀ z, z∉K → f z=0)
    (hsigned : ∀ k z (v : Fin q→NativeE m),
      f (D.deck k z) (fun j=>D.deck k (v j))=B.deck () k (f z v))
    (harrow : ∀ k z, B.transition k z=B.deck () k) : OrderedCore D V B R := by
  refine NativeCompactCore.ofFamily (fun _ z=>f z) (fun _=>hf.contDiffOn) ?_
    (D.projection '' K) (hK.image D.projection_continuous) ?_ ?_
  · constructor
    · intro i k z hz
      cases i
      apply ContinuousMultilinearMap.ext
      intro v
      erw [R.deck_apply () k z hz]
      have h := hsigned k z (fun j=>(D.deck k).symm (v j))
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
    · intro k z hz
      apply ContinuousMultilinearMap.ext
      intro v
      erw [R.overlap_apply k z hz,harrow k z]
      have h := hsigned k z (fun j=>(D.deck k).symm (v j))
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  · intro i z hz hp
    exact hzero z (fun h=>hp ⟨z,h,rfl⟩)
  · intro i z hz
    exact False.elim (hz (mem_univ z))

theorem ofField_read (f : NativeE m → NativeOrdered m q V) (hf : ContDiff ℝ ∞ f)
    (K : Set (NativeE m)) (hK : IsCompact K) (hzero : ∀ z, z∉K → f z=0)
    (hsigned : ∀ k z (v : Fin q→NativeE m),
      f (D.deck k z) (fun j=>D.deck k (v j))=B.deck () k (f z v))
    (harrow : ∀ k z, B.transition k z=B.deck () k)
    (i : (atlas D).Chart) (z : NativeE m) :
    (ofField D V B R f hf K hK hzero hsigned harrow).val i z=f z := rfl

theorem core_signed (s : OrderedCore D V B R) (k : ZMod n) (z : NativeE m)
    (v : Fin q→NativeE m) :
    s.val () (D.deck k z) (fun j=>D.deck k (v j))=B.deck () k (s.val () z v) := by
  have h := congrArg (fun T=>T (fun j=>D.deck k (v j)))
    ((NativeCompactCore.core_compatible s).1 () k z (mem_univ z))
  erw [R.deck_apply () k z (mem_univ z)] at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem core_smooth (s : OrderedCore D V B R) : ContDiff ℝ ∞ (s.val ()) :=
  contDiffOn_univ.mp (NativeCompactCore.core_smooth s ())

theorem core_support (s : OrderedCore D V B R) :
    ∃ K : Set (NativeE m), IsCompact K ∧ ∀ z,z∉K→s.val () z=0 := by
  obtain ⟨K,hK,hzero⟩ := NativeCompactCore.core_compactlySupported s
  exact ⟨D.projection ⁻¹' K,compact_preimage D hK,
    fun z hz=>hzero () z (mem_univ z) hz⟩

theorem ofField_unique (f : NativeE m → NativeOrdered m q V) (hf : ContDiff ℝ ∞ f)
    (K : Set (NativeE m)) (hK : IsCompact K) (hzero : ∀ z, z∉K → f z=0)
    (hsigned : ∀ k z (v : Fin q→NativeE m),
      f (D.deck k z) (fun j=>D.deck k (v j))=B.deck () k (f z v))
    (harrow : ∀ k z, B.transition k z=B.deck () k)
    (s : OrderedCore D V B R) (hs : ∀ z, s.val () z=f z) :
    s=ofField D V B R f hf K hK hzero hsigned harrow := by
  apply Subtype.ext
  funext i z
  cases i
  exact hs z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas
