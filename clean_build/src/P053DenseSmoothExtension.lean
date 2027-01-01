import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Separation.Hausdorff

/-! Glue actual local smooth extensions from a dense regular locus.
Equality on the regular locus determines the value on the entire open
domain.  The zero value outside that domain is only an atlas convention;
smoothness is asserted on the open chart domain. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 220000
open Set Function Filter
open scoped Topology ContDiff
namespace P053.DenseSmoothExtension
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure LocalModel (U D : Set E) (f : E → F) (x : E) where
  domain : Set E
  isOpen : IsOpen domain
  centre : x ∈ domain
  subset : domain ⊆ U
  value : E → F
  smooth : ContDiffOn ℝ ∞ value domain
  readback : EqOn value f (domain ∩ D)

variable (U D : Set E)
  (hdense : ∀ V : Set E, IsOpen V → V ⊆ U → V ⊆ closure (V ∩ D))

def extension (f : E → F) (hlocal : ∀ x ∈ U, Nonempty (LocalModel U D f x)) : E → F :=
  fun x => if hx : x ∈ U then (Classical.choice (hlocal x hx)).value x else 0

theorem extension_zero_out (f : E → F)
    (hlocal : ∀ x ∈ U, Nonempty (LocalModel U D f x)) (x : E) (hx : x ∉ U) :
    extension U D f hlocal x = 0 := by simp only [extension,dif_neg hx]

theorem extension_readback (f : E → F)
    (hlocal : ∀ x ∈ U, Nonempty (LocalModel U D f x)) :
    EqOn (extension U D f hlocal) f (U ∩ D) := by
  intro x hx
  simp only [extension,dif_pos hx.1]
  exact (Classical.choice (hlocal x hx.1)).readback
    ⟨(Classical.choice (hlocal x hx.1)).centre,hx.2⟩

include hdense in
theorem local_models_equal {f : E → F} {x y : E}
    (P : LocalModel U D f x) (Q : LocalModel U D f y) :
    EqOn P.value Q.value (P.domain ∩ Q.domain) := by
  have he : EqOn P.value Q.value ((P.domain ∩ Q.domain) ∩ D) := by
    intro z hz
    exact (P.readback ⟨hz.1.1,hz.2⟩).trans (Q.readback ⟨hz.1.2,hz.2⟩).symm
  exact he.of_subset_closure
    (P.smooth.continuousOn.mono inter_subset_left)
    (Q.smooth.continuousOn.mono inter_subset_right) inter_subset_left
    (hdense _ (P.isOpen.inter Q.isOpen) (fun z hz => P.subset hz.1))

include hdense in
theorem extension_local {f : E → F}
    (hlocal : ∀ x ∈ U, Nonempty (LocalModel U D f x)) {x : E}
    (P : LocalModel U D f x) : EqOn (extension U D f hlocal) P.value P.domain := by
  intro y hy
  have hyU := P.subset hy
  simp only [extension,dif_pos hyU]
  exact local_models_equal U D hdense (Classical.choice (hlocal y hyU)) P
    ⟨(Classical.choice (hlocal y hyU)).centre,hy⟩

include hdense in
theorem extension_smooth (f : E → F)
    (hlocal : ∀ x ∈ U, Nonempty (LocalModel U D f x)) :
    ContDiffOn ℝ ∞ (extension U D f hlocal) U := by
  intro x hx
  let P := Classical.choice (hlocal x hx)
  have he : extension U D f hlocal =ᶠ[𝓝 x] P.value := by
    filter_upwards [P.isOpen.mem_nhds P.centre] with y hy
    exact extension_local U D hdense hlocal P hy
  exact ((P.smooth.contDiffAt (P.isOpen.mem_nhds P.centre)).congr_of_eventuallyEq he).contDiffWithinAt

include hdense in
theorem unique (hU : IsOpen U) {f g h : E → F}
    (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hgf : EqOn g f (U ∩ D)) (hhf : EqOn h f (U ∩ D)) : EqOn g h U := by
  have he : EqOn g h (U ∩ D) := fun x hx => (hgf hx).trans (hhf hx).symm
  exact he.of_subset_closure hg hh inter_subset_left (hdense U hU Subset.rfl)

include hdense in
theorem extension_unique (hU : IsOpen U) (f : E → F)
    (hlocal : ∀ x ∈ U, Nonempty (LocalModel U D f x)) {g : E → F}
    (hg : ContDiffOn ℝ ∞ g U) (hgf : EqOn g f (U ∩ D)) :
    EqOn (extension U D f hlocal) g U :=
  unique U D hdense hU (extension_smooth U D hdense f hlocal).continuousOn hg.continuousOn
    (extension_readback U D f hlocal) hgf

variable {A : Type w} [AddCommGroup A] [Module ℝ A]

include hdense in
def linearExtension (hU : IsOpen U) (f : A →ₗ[ℝ] E → F)
    (hlocal : ∀ a x, x ∈ U → Nonempty (LocalModel U D (f a) x)) : A →ₗ[ℝ] E → F where
  toFun a := extension U D (f a) (hlocal a)
  map_add' a b := by
    funext x
    by_cases hx : x ∈ U
    · apply extension_unique U D hdense hU (f (a+b)) (hlocal (a+b))
        ((extension_smooth U D hdense (f a) (hlocal a)).add
          (extension_smooth U D hdense (f b) (hlocal b))) _ hx
      intro y hy
      simp only [Pi.add_apply,extension_readback U D (f a) (hlocal a) hy,
        extension_readback U D (f b) (hlocal b) hy,map_add]
    · simp only [extension_zero_out U D _ _ x hx,Pi.add_apply,add_zero]
  map_smul' r a := by
    funext x
    by_cases hx : x ∈ U
    · apply extension_unique U D hdense hU (f (r • a)) (hlocal (r • a))
        ((extension_smooth U D hdense (f a) (hlocal a)).const_smul r) _ hx
      intro y hy
      simp only [Pi.smul_apply,extension_readback U D (f a) (hlocal a) hy,
        map_smul,RingHom.id_apply]
    · simp only [extension_zero_out U D _ _ x hx,Pi.smul_apply,smul_zero,RingHom.id_apply]

#print axioms extension_readback
#print axioms local_models_equal
#print axioms extension_smooth
#print axioms extension_unique
#print axioms linearExtension
end P053.DenseSmoothExtension
