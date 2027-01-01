import P012OutgoingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012NativeChartSeam
open Geometry Geometry.GG02 GC03

variable {E V W M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace M]
  (es : Coord 4 ≃L[ℝ] E)
  (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
  (j : OpenPartialHomeomorph (Coord 4) M)
  (A : Set (Coord 4)) (B : Set E)

def sourceDomain : Set (Coord 4) := A ∩ es ⁻¹' B

def targetDomain : Set (Coord 4) := P '' sourceDomain es A B

def retainedRepresentative (H : E × V → W) (z : Coord 4 × V) : W :=
  H (es z.1,z.2)

/-- The cap representative uses the literal original native inverse. -/
def capRepresentative (H : E × V → W) (z : Coord 4 × V) : W :=
  H (native895Inverse es P j (j z.1),z.2)

/-- Pullback along the literal coordinate expression of the original forward
map, namely j ∘ P ∘ es.symm. -/
def capPulledBack (H : E × V → W) (z : Coord 4 × V) : W :=
  capRepresentative es P j H (P z.1,z.2)

variable (oA : IsOpen A) (oB : IsOpen B) (sub : A⊆P.source)
  (inverseSmooth : ContDiffOn ℝ ∞ (P.symm : Coord 4 → Coord 4) (P '' A))
  (leftInverse : LeftInvOn (native895Inverse es P j) (native895Forward es P j) (es '' A))
  (H : E × V → W) (smoothH : ContDiffOn ℝ ∞ H (B ×ˢ univ))

include oA oB in
theorem sourceDomain_isOpen : IsOpen (sourceDomain es A B) :=
  oA.inter (oB.preimage es.continuous)

include oA oB sub in
theorem targetDomain_isOpen : IsOpen (targetDomain es P A B) :=
  P.isOpen_image_of_subset_source (sourceDomain_isOpen es A B oA oB) (fun _ h=>sub h.1)

include leftInverse in
private theorem inverse_at_post (u : Coord 4) (hu : u∈A) :
    native895Inverse es P j (j (P u))=es u := by
  have h := leftInverse (show es u∈es '' A from ⟨u,hu,rfl⟩)
  simpa [native895Forward] using h

include leftInverse in
/-- Equality is proved on an actual open overlap. -/
theorem same_on_overlap :
    EqOn (capPulledBack es P j H) (retainedRepresentative es H)
      (sourceDomain es A B ×ˢ univ) := by
  intro z hz
  unfold capPulledBack capRepresentative retainedRepresentative
  rw [inverse_at_post es P j A leftInverse z.1 hz.1.1]

include smoothH in
theorem retained_joint_smooth :
    ContDiffOn ℝ ∞ (retainedRepresentative es H) (sourceDomain es A B ×ˢ univ) :=
  smoothH.comp ((es.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun z hz=>⟨hz.1.2,hz.2⟩)

include sub inverseSmooth leftInverse smoothH in
/-- Smoothness of the actual cap representative in its original cap chart.
The coordinate inverse is the one present in the original native packet. -/
theorem cap_joint_smooth :
    ContDiffOn ℝ ∞ (capRepresentative es P j H) (targetDomain es P A B ×ˢ univ) := by
  have invBase : ContDiffOn ℝ ∞
      (fun z : Coord 4 × V=>es (P.symm z.1)) (targetDomain es P A B ×ˢ univ) :=
    es.contDiff.comp_contDiffOn
      (inverseSmooth.comp contDiff_fst.contDiffOn (by
        rintro z ⟨⟨u,hu,eq⟩,_⟩
        exact ⟨u,hu.1,eq⟩))
  have raw := smoothH.comp (invBase.prodMk contDiff_snd.contDiffOn) (by
    rintro z ⟨⟨u,hu,eq⟩,_⟩
    constructor
    · change es (P.symm z.1)∈B
      rw [←eq,P.left_inv (sub hu.1)]
      exact hu.2
    · exact mem_univ _)
  apply raw.congr
  rintro z ⟨⟨u,hu,eq⟩,_⟩
  change H (native895Inverse es P j (j z.1),z.2)=H (es (P.symm z.1),z.2)
  rw [←eq,inverse_at_post es P j A leftInverse u hu.1,P.left_inv (sub hu.1)]

include leftInverse smoothH in
theorem pulled_back_joint_smooth :
    ContDiffOn ℝ ∞ (capPulledBack es P j H) (sourceDomain es A B ×ˢ univ) :=
  (retained_joint_smooth es A B H smoothH).congr
    (same_on_overlap es P j A B leftInverse H)

include oA oB leftInverse smoothH in
/-- Every finite mixed derivative is taken at a point where both actual
representatives are C∞. The common source is open and includes all base and
fibre directions. -/
theorem all_mixed_jets (order : ℕ) (u : Coord 4)
    (hu : u∈sourceDomain es A B) (v : V) :
    ContDiffAt ℝ ∞ (capPulledBack es P j H) (u,v) ∧
    ContDiffAt ℝ ∞ (retainedRepresentative es H) (u,v) ∧
    iteratedFDeriv ℝ order (capPulledBack es P j H) (u,v)=
      iteratedFDeriv ℝ order (retainedRepresentative es H) (u,v) := by
  have neigh : (sourceDomain es A B ×ˢ (univ : Set V))∈𝓝 (u,v) :=
    ((sourceDomain_isOpen es A B oA oB).prod isOpen_univ).mem_nhds ⟨hu,mem_univ _⟩
  have germ : capPulledBack es P j H =ᶠ[𝓝 (u,v)] retainedRepresentative es H := by
    filter_upwards [neigh] with z hz
    exact same_on_overlap es P j A B leftInverse H hz
  exact ⟨(pulled_back_joint_smooth es P j A B leftInverse H smoothH).contDiffAt neigh,
    (retained_joint_smooth es A B H smoothH).contDiffAt neigh,
    (Filter.EventuallyEq.iteratedFDeriv ℝ germ order).eq_of_nhds⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012NativeChartSeam
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012NativeChartSeam.cap_joint_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012NativeChartSeam.all_mixed_jets
