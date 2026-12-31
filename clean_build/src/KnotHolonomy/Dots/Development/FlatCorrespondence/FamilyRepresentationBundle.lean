import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationBundle

/-! The actual full-group bundle of a continuous family of representations.
Joint continuity is proved from genuine constant spatial path-word germs and
actual parameter continuity. Its native topology is not assumed to be a product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {T : Type*} [TopologicalSpace T] {ι : Type*} {b : X}
  (C : SimplyConnectedOpenCover X ι) (p : (x : X) → Path.Homotopic.Quotient b x)
  {G : Type*} [Group G] (ρ : T → (FundamentalGroup X b →* G))

/-- The existing representation transition evaluated at the actual parameter. -/
def familyRepresentationTransition (i j : ι) (z : X × T) : G :=
  representationTransition C p (ρ z.2) i j z.1

@[simp] theorem familyRepresentationTransition_self (i : ι) (z : X × T) :
    familyRepresentationTransition C p ρ i i z = 1 :=
  representationTransition_self C p (ρ z.2) i z.1

theorem familyRepresentationTransition_comp (i j k : ι) (z : X × T) :
    familyRepresentationTransition C p ρ j k z * familyRepresentationTransition C p ρ i j z =
      familyRepresentationTransition C p ρ i k z :=
  representationTransition_comp C p (ρ z.2) i j k z.1

/-- The actual spatial path-frame word is constant as a germ, independently of
the parameter. No continuity of the globally chosen reference paths is used. -/
theorem familyRepresentationTransition_word_germ (i j : ι) {z : X × T}
    (hz : z.1 ∈ C.baseSet i ∩ C.baseSet j) :
    (fun w => familyRepresentationTransition C p ρ i j w) =ᶠ[𝓝 z]
      (fun w => ρ w.2 (frameChangeLoop (localFrameAt p (C.simplyConnected i) z.1)
        (localFrameAt p (C.simplyConnected j) z.1))) := by
  have h := frameChangeLoop_eventually_eq p (C.simplyConnected i) (C.simplyConnected j)
    (C.isOpen_baseSet i) (C.isOpen_baseSet j) hz
  filter_upwards [continuous_fst.continuousAt.eventually h] with w hw
  exact congrArg (ρ w.2) hw

variable [TopologicalSpace G] [ContinuousMul G]
  (hρ : ∀ γ, Continuous (fun t => ρ t γ))
include hρ

/-- Joint parameter/base continuity follows from the proved constant-word germ. -/
theorem familyRepresentationTransition_continuousAt (i j : ι) {z : X × T}
    (hz : z.1 ∈ C.baseSet i ∩ C.baseSet j) :
    ContinuousAt (familyRepresentationTransition C p ρ i j) z := by
  exact ((hρ _).continuousAt.comp continuous_snd.continuousAt).congr_of_eventuallyEq
    (familyRepresentationTransition_word_germ C p ρ i j hz)

/-- The actual native full-group family bundle over the product base. The
carrier, local trivializations and topology are supplied by FiberBundleCore. -/
def familyRepresentationBundleCore : FiberBundleCore ι (X × T) G where
  baseSet i := C.baseSet i ×ˢ univ
  isOpen_baseSet i := (C.isOpen_baseSet i).prod isOpen_univ
  indexAt z := C.indexAt z.1
  mem_baseSet_at z := ⟨C.mem_baseSet_at z.1, mem_univ _⟩
  coordChange i j z u := familyRepresentationTransition C p ρ i j z * u
  coordChange_self i z _ u := by rw [familyRepresentationTransition_self, one_mul]
  continuousOn_coordChange i j := by
    have hc : ContinuousOn (familyRepresentationTransition C p ρ i j)
        ((C.baseSet i ×ˢ (univ : Set T)) ∩ (C.baseSet j ×ˢ univ)) := by
      intro z hz
      exact (familyRepresentationTransition_continuousAt C p ρ hρ i j ⟨hz.1.1, hz.2.1⟩).continuousWithinAt
    exact (hc.comp continuous_fst.continuousOn (fun _ h => h.1)).mul
      continuous_snd.continuousOn
  coordChange_comp i j k z _ u := by
    rw [← mul_assoc, familyRepresentationTransition_comp]

/-- The full family transition restricts exactly to the original fixed-time
bundle transition. This alone does not identify the two total-space topologies. -/
theorem familyRepresentationBundleCore_slice_coordChange (t : T) (i j : ι) (x : X) (u : G) :
    (familyRepresentationBundleCore C p ρ hρ).coordChange i j (x, t) u =
      (representationBundleCore C p (ρ t)).coordChange i j x u := rfl

/-- The same genuine right principal action survives in the family carrier. -/
def familyBundleRight (e : (familyRepresentationBundleCore C p ρ hρ).TotalSpace) (g : G) :
    (familyRepresentationBundleCore C p ρ hρ).TotalSpace :=
  ⟨e.proj, (show G from e.snd) * g⟩

@[simp] theorem familyBundleRight_one (e : (familyRepresentationBundleCore C p ρ hρ).TotalSpace) :
    familyBundleRight C p ρ hρ e 1 = e := by
  cases e
  simp [familyBundleRight]

theorem familyBundleRight_mul (e : (familyRepresentationBundleCore C p ρ hρ).TotalSpace) (g h : G) :
    familyBundleRight C p ρ hρ (familyBundleRight C p ρ hρ e g) h =
      familyBundleRight C p ρ hρ e (g * h) := by
  simp [familyBundleRight, mul_assoc]

/-- Every actual native chart retains the full principal right action. -/
theorem familyBundle_localTriv_right (i : ι)
    (e : (familyRepresentationBundleCore C p ρ hρ).TotalSpace) (g : G) :
    ((familyRepresentationBundleCore C p ρ hρ).localTriv i (familyBundleRight C p ρ hρ e g)).2 =
      ((familyRepresentationBundleCore C p ρ hρ).localTriv i e).2 * g := by
  change familyRepresentationTransition C p ρ (C.indexAt e.proj.1) i e.proj * ((show G from e.snd) * g) =
    (familyRepresentationTransition C p ρ (C.indexAt e.proj.1) i e.proj * (show G from e.snd)) * g
  exact (mul_assoc _ _ _).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
