import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering
import TauCeti.Topology.Covering.Homeomorph

/-!
The unchanged radius-preserving q_n on an actual punctured disk, and its
product with an arbitrary base. The two product-cover arguments below are
proved here from the elementary evenly-covered definition; their proof
bodies are adapted from TauCeti/Topology/Covering/Prod.lean, commit
 d2083f0f1dd2136d02467ba36efbbe1af612e89c (Apache-2.0, Tau Ceti contributors).
No covering classification or geometric cap hypothesis is inserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric

namespace KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceNativeAngleCovering SourceNativeAngleCoverTopology

section Product
variable {E X F Y A B : Type*}
  [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B] {f : E → X} {g : F → Y} {x : X} {y : Y}

theorem evenlyCovered_product (hf : IsEvenlyCovered f x A) (hg : IsEvenlyCovered g y B) :
    IsEvenlyCovered (Prod.map f g) (x,y) (A × B) := by
  rcases hf with ⟨hA,U,hx,hU,hfU,H,hH⟩
  rcases hg with ⟨hB,V,hy,hV,hgV,K,hK⟩
  letI := hA
  letI := hB
  refine ⟨inferInstance,U ×ˢ V,⟨hx,hy⟩,hU.prod hV,hfU.prod hgV,?_,?_⟩
  · exact (Homeomorph.Set.prod (f ⁻¹' U) (g ⁻¹' V)).trans
      ((H.prodCongr K).trans ((Homeomorph.prodProdProdComm U A V B).trans
        ((Homeomorph.Set.prod U V).symm.prodCongr (Homeomorph.refl (A × B)))))
  · intro z
    exact Prod.ext (hH ⟨z.1.1,z.2.1⟩) (hK ⟨z.1.2,z.2.2⟩)

theorem covering_product (hf : IsCoveringMap f) (hg : IsCoveringMap g) :
    IsCoveringMap (Prod.map f g) :=
  fun z => (evenlyCovered_product (hf z.1) (hg z.2)).to_isEvenlyCovered_preimage
end Product

def puncturedNativeDisk (r : ℝ) : Set E2 := {v | v≠0 ∧ ‖v‖<r}

theorem puncturedNativeDisk_isOpen (r : ℝ) : IsOpen (puncturedNativeDisk r) :=
  (isClosed_singleton : IsClosed ({0} : Set E2)).isOpen_compl.inter
    (isOpen_lt continuous_norm continuous_const)

def nativeDiskCover (n : ℕ) (r : ℝ) (v : puncturedNativeDisk r) : puncturedNativeDisk r :=
  ⟨coverMap n v.val,coverMap_ne_zero n v.property.1,by rw [coverMap_norm];exact v.property.2⟩

theorem nativeDiskCover_value (n : ℕ) (r : ℝ) (v : puncturedNativeDisk r) :
    (nativeDiskCover n r v).val=coverMap n v.val := rfl

theorem nativeDiskCover_continuous (n : ℕ) (r : ℝ) : Continuous (nativeDiskCover n r) :=
  ((actualAngleCover_continuous n).comp continuous_subtype_val).subtype_mk _

def nativeDiskPreimageHomeomorph (n : ℕ) (r : ℝ) :
    puncturedNativeDisk r ≃ₜ (coverMap n ⁻¹' puncturedNativeDisk r) :=
  Homeomorph.setCongr (by
    ext v
    change (v≠0 ∧ ‖v‖<r) ↔ (coverMap n v≠0 ∧ ‖coverMap n v‖<r)
    exact and_congr (not_congr (actualAngleCover_eq_zero_iff n v)).symm
      (by rw [coverMap_norm]))

theorem nativeDiskCover_isCoveringMap (n : ℕ) (hn : 0<n) (r : ℝ) :
    IsCoveringMap (nativeDiskCover n r) := by
  have h : IsCoveringMapOn (coverMap n) (puncturedNativeDisk r) :=
    (actualAngleCover_isCoveringMapOn n hn).mono (fun _ h => h.1)
  exact h.isCoveringMap_restrictPreimage.comp_homeomorph (nativeDiskPreimageHomeomorph n r)

theorem nativeDiskCover_surjective (n : ℕ) (hn : 0<n) (r : ℝ) :
    Surjective (nativeDiskCover n r) := by
  intro y
  obtain ⟨v,hv⟩ := coverMap_surjective (n := n) hn.ne' y.val
  have hv0 : v≠0 := by
    intro he
    exact y.property.1 (hv.symm.trans (he ▸ actualAngleCover_zero n))
  have hvn : ‖v‖<r := by rw [←coverMap_norm n v,hv];exact y.property.2
  exact ⟨⟨v,hv0,hvn⟩,Subtype.ext hv⟩

def nativeProductDiskCover (A : Type*) [TopologicalSpace A] (n : ℕ) (r : ℝ) :
    A × puncturedNativeDisk r → A × puncturedNativeDisk r := Prod.map id (nativeDiskCover n r)

theorem nativeProductDiskCover_isCoveringMap (A : Type*) [TopologicalSpace A]
    (n : ℕ) (hn : 0<n) (r : ℝ) : IsCoveringMap (nativeProductDiskCover A n r) :=
  covering_product (Homeomorph.refl A).isCoveringMap (nativeDiskCover_isCoveringMap n hn r)

theorem nativeProductDiskCover_surjective (A : Type*) [TopologicalSpace A]
    (n : ℕ) (hn : 0<n) (r : ℝ) : Surjective (nativeProductDiskCover A n r) := by
  intro y
  obtain ⟨v,hv⟩ := nativeDiskCover_surjective n hn r y.2
  exact ⟨(y.1,v),Prod.ext rfl hv⟩

#print axioms nativeDiskCover_isCoveringMap
#print axioms nativeProductDiskCover_isCoveringMap
end KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
