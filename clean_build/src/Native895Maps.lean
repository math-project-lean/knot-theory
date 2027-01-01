import Native895Gate
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
  [TopologicalSpace M] [ChartedSpace H M]

def native895Forward (es : Coord 4 ≃L[ℝ] E)
    (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
    (j : OpenPartialHomeomorph (Coord 4) M) : E→M :=
  fun z => j (P (es.symm z))

def native895Inverse (es : Coord 4 ≃L[ℝ] E)
    (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
    (j : OpenPartialHomeomorph (Coord 4) M) : M→E :=
  fun y => es (P.symm (j.symm y))

theorem native895_domains_and_inverse
    (es : Coord 4 ≃L[ℝ] E) (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
    (j : OpenPartialHomeomorph (Coord 4) M)
    (A : Set (Coord 4)) (oA : IsOpen A) (sub : A⊆P.source) (maps : MapsTo P A j.source) :
    IsOpen (es '' A) ∧ IsOpen (j '' (P '' A)) ∧
    MapsTo (native895Forward es P j) (es '' A) (j '' (P '' A)) ∧
    MapsTo (native895Inverse es P j) (j '' (P '' A)) (es '' A) ∧
    LeftInvOn (native895Inverse es P j) (native895Forward es P j) (es '' A) ∧
    RightInvOn (native895Inverse es P j) (native895Forward es P j) (j '' (P '' A)) := by
  have psub : P '' A⊆j.source := by rintro _ ⟨x,hx,rfl⟩; exact maps hx
  refine ⟨es.toHomeomorph.isOpenMap _ oA,
    j.isOpen_image_of_subset_source (P.isOpen_image_of_subset_source oA sub) psub,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨P x,⟨x,hx,rfl⟩,by simp [native895Forward]⟩
  · rintro _ ⟨v,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp [native895Inverse,j.left_inv (maps hx),P.left_inv (sub hx)]⟩
  · rintro _ ⟨x,hx,rfl⟩
    simp [native895Forward,native895Inverse,j.left_inv (maps hx),P.left_inv (sub hx)]
  · rintro _ ⟨v,⟨x,hx,rfl⟩,rfl⟩
    simp [native895Forward,native895Inverse,j.left_inv (maps hx),P.left_inv (sub hx)]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
