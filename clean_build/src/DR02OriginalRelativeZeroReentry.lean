import SC01ActualLocalForms
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10

/- Source candidate only. CP5 and canonical GC10 have not been jointly admitted here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 720
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02OriginalRelativeZeroReentry
open SC01 DR01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

private def emptyVec (T : Type*) : Fin 0 → T := fun i => Fin.elim0 i

section Scalar
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def eval0 (a : NativeSmooth (M := M) I 0) (z : M) : ℂ :=
  a.val z (emptyVec _)

private def point0 (g : M → ℂ) : PointForms (M := M) I 0 :=
  fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I z) (Fin 0) (g z)

omit [IsManifold I ∞ M] in
private theorem coord0 (g : M → ℂ) (p : M) :
    nativeCoordinate I 0 (point0 I g) p =
      fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (g ((extChartAt I p).symm z)) := by
  funext z
  ext v
  rfl

-- Use the genuine isometry on 0-forms; no evaluation estimate or compactness assumption.
private def basis0 :
    ℂ →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap

def ofScalar0 (g : M → ℂ) (hg : ContMDiff I 𝓘(ℝ,ℂ) ∞ g) :
    NativeSmooth (M := M) I 0 := by
  refine ⟨point0 I g, ?_⟩
  intro p
  rw [coord0]
  have h : ContDiffOn ℝ ∞ (g ∘ (extChartAt I p).symm) (extChartAt I p).target :=
    contMDiffOn_iff_contDiffOn.mp
      (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  exact (basis0 (E := E)).contDiff.comp_contDiffOn h

theorem eval0_ofScalar (g : M → ℂ) (hg : ContMDiff I 𝓘(ℝ,ℂ) ∞ g) :
    eval0 I (ofScalar0 I g hg) = g := rfl

omit [IsManifold I ∞ M] in
theorem ext0_of_eval {a b : NativeSmooth (M := M) I 0}
    (h : eval0 I a = eval0 I b) : a = b := by
  apply Subtype.ext
  funext p
  ext v
  have hv : v = emptyVec _ := Subsingleton.elim _ _
  rw [hv]
  exact congrFun h p

omit [IsManifold I ∞ M] in
theorem eval0_smooth (a : NativeSmooth (M := M) I 0) :
    ContMDiff I 𝓘(ℝ,ℂ) ∞ (eval0 I a) := by
  intro p
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  have hInv :
      ContDiff ℝ ∞
        ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm :
          (E [⋀^Fin 0]→L[ℝ] ℂ) → ℂ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.contDiff
  have hc := hInv.comp_contDiffOn (a.property p)
  have he : (fun z => (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm
      (nativeCoordinate I 0 a.val p z)) = eval0 I a ∘ (extChartAt I p).symm := by
    funext z
    change a.val ((extChartAt I p).symm z) _ = a.val ((extChartAt I p).symm z) _
    exact congrArg (a.val ((extChartAt I p).symm z)) (Subsingleton.elim _ _)
  change ContDiffOn ℝ ∞ (fun z =>
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm
      (nativeCoordinate I 0 a.val p z)) (extChartAt I p).target at hc
  rw [he] at hc
  have hz : extChartAt I p p ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source (mem_extChartAt_source _)
  exact (hc _ hz).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz)
end Scalar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => Filled x d n
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)

def LocalScalar (V : TopologicalSpace.Opens F) :=
  letI := capFilledChartedSpace x d n hn
  {g : V → ℂ // ContMDiff IF 𝓘(ℝ,ℂ) ∞ g ∧
    ∀ z : V, z.val ∈ actualBoundary x d n hn → g z = 0}

def localScalarEquiv (V : TopologicalSpace.Opens F) :
    localRelative x d n hn V 0 ≃ LocalScalar x d n hn V := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨eval0 IF a.val, eval0_smooth IF a.val,
      fun z hz => localRelative_zero_of_mem_boundary x d n hn V a z hz _⟩
  · intro g
    refine ⟨ofScalar0 IF g.val g.property.1, ?_⟩
    change localTrace x d n hn V 0 _ = 0
    apply Subtype.ext
    funext b
    ext v
    change g.val (localBoundaryInclusion x d n hn V b) = 0
    exact g.property.2 _ b.val.property
  · intro a
    apply Subtype.ext
    apply ext0_of_eval IF
    rfl
  · intro g
    apply Subtype.ext
    rfl


def GlobalScalar :=
  letI := capFilledChartedSpace x d n hn
  {g : F → ℂ // ContMDiff IF 𝓘(ℝ,ℂ) ∞ g ∧
    ∀ z, z ∈ actualBoundary x d n hn → g z = 0}

def globalScalarEquiv : Erel x d n hn 0 ≃ GlobalScalar x d n hn := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨eval0 IF a.val, eval0_smooth IF a.val, ?_⟩
    intro z hz
    have htrace : tangentialTrace x d n hn 0 a.val = 0 := a.property
    have he := congrArg (fun b : OmegaB x d n hn 0 =>
      b.val ⟨z,hz⟩ (emptyVec _)) htrace
    change a.val.val z _ = 0 at he
    exact (congrArg (a.val.val z) (Subsingleton.elim _ _)).trans he
  · intro g
    refine ⟨ofScalar0 IF g.val g.property.1, ?_⟩
    change tangentialTrace x d n hn 0 _ = 0
    apply Subtype.ext
    funext b
    ext v
    change g.val b.val = 0
    exact g.property.2 _ b.property
  · intro a
    apply Subtype.ext
    apply ext0_of_eval IF
    rfl
  · intro g
    apply Subtype.ext
    rfl


theorem eval_restrict0 (V : TopologicalSpace.Opens F) (a : Erel x d n hn 0) (z : V) :
    (localScalarEquiv x d n hn V (restrictRelative x d n hn V 0 a)).val z =
      (globalScalarEquiv x d n hn a).val z.val := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  change a.val.val z.val _ = a.val.val z.val _
  exact congrArg (a.val.val z.val) (Subsingleton.elim _ _)

section Partition
variable {Y J : Type*} [TopologicalSpace Y] [TopologicalSpace J]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [ChartedSpace J Y]
  (IY : ModelWithCorners ℝ EY J)
  {L : Type*} {region : L → Set Y} {F0 : Set Y}
  (D : GC10Data F0 L region (ContMDiff IY 𝓘(ℝ,ℝ) ∞))
  (j : CapFilledCarrier x d n → Y) (hcont : Continuous j)
  (hj : letI := capFilledChartedSpace x d n hn; ContMDiff IF IY ∞ j)
  (ho : ∀ l, IsOpen (region l)) (hF : ∀ z, j z ∈ F0)

def slot (i : ↥D.labels) : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨j ⁻¹' region (D.index i), (ho (D.index i)).preimage hcont⟩

def weight (i : ↥D.labels) (z : CapFilledCarrier x d n) : ℝ := D.weight i.val (j z)

theorem weight_support (i : ↥D.labels) :
    tsupport (weight x d n IY D j i) ⊆ (slot x d n IY D j hcont ho i : Set F) := by
  apply (closure_minimal (s := Function.support (weight x d n IY D j i))
    (t := j ⁻¹' tsupport (D.weight i.val)) ?_ (isClosed_closure.preimage hcont)).trans
  · exact preimage_mono (D.subordinate i)
  · intro z hz
    exact subset_closure hz

def scalarExt (U : TopologicalSpace.Opens F) (ρ : F → ℝ) (g : U → ℂ) (z : F) : ℂ :=
  if hz : z ∈ U then (ρ z : ℂ) * g ⟨z,hz⟩ else 0

theorem scalarExt_smooth (U : TopologicalSpace.Opens F) (ρ : F → ℝ) (g : U → ℂ)
    (hρ : letI := capFilledChartedSpace x d n hn; ContMDiff IF 𝓘(ℝ,ℝ) ∞ ρ)
    (hg : letI := capFilledChartedSpace x d n hn; ContMDiff IF 𝓘(ℝ,ℂ) ∞ g)
    (hs : tsupport ρ ⊆ (U : Set F)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF 𝓘(ℝ,ℂ) ∞ (scalarExt x d n U ρ g) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  have hcast : ContMDiff IF 𝓘(ℝ,ℂ) ∞ (fun z => (ρ z : ℂ)) :=
    (contMDiff_iff_contDiff.mpr Complex.ofRealCLM.contDiff).comp hρ
  intro z
  by_cases hz : z ∈ U
  · let ell : F → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else ⟨z,hz⟩
    have hellVal (y : F) (hy : y ∈ U) : (ell y).val = y := by
      simp [ell, hy]
    have hell : ContMDiffOn IF IF ∞ ell U := by
      intro y hy
      apply (ContMDiffWithinAt.subtypeVal_comp_iff U ell U y).mp
      have hid : ContMDiffWithinAt IF IF ∞ (id : F → F) U y :=
        contMDiffWithinAt_id
      exact hid.congr hellVal (hellVal y hy)
    have hOn : ContMDiffOn IF 𝓘(ℝ,ℂ) ∞ (scalarExt x d n U ρ g) U := by
      let IC := 𝓘(ℝ, ℂ)
      have hm : ContMDiff (IC.prod IC) IC ∞ (fun z : ℂ × ℂ => z.1 * z.2) := by
        dsimp only [IC]
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (contDiff_fst.mul contDiff_snd).contMDiff
      apply (hm.comp_contMDiffOn (hcast.contMDiffOn.prodMk (hg.comp_contMDiffOn hell))).congr
      intro y hy
      have hmem : y ∈ U := hy
      change (if hz : y ∈ U then (ρ y : ℂ) * g ⟨y,hz⟩ else 0) =
        (ρ y : ℂ) * g (if hy : y ∈ U then ⟨y,hy⟩ else ⟨z,hz⟩)
      simp only [dite_eq_left hmem]
    exact hOn.contMDiffAt (U.isOpen.mem_nhds hz)
  · have hz' : z ∈ (tsupport ρ)ᶜ := fun h => hz (hs h)
    have he : scalarExt x d n U ρ g =ᶠ[𝓝 z] (fun _ => (0:ℂ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz'] with y hy
      have h0 : ρ y = 0 := by
        by_contra hne
        exact hy (subset_closure hne)
      by_cases hyU : y ∈ U <;> simp [scalarExt, hyU, h0]
    exact contMDiff_const.contMDiffAt.congr_of_eventuallyEq he

def rawOne (i : D.labels) (a : localRelative x d n hn (slot x d n IY D j hcont ho i) 0)
    (z : F) : ℂ :=
  scalarExt x d n (slot x d n IY D j hcont ho i) (weight x d n IY D j i)
    (localScalarEquiv x d n hn _ a).val z

theorem rawOne_readback (i : D.labels)
    (a : localRelative x d n hn (slot x d n IY D j hcont ho i) 0) (z : F) :
    rawOne x d n hn IY D j hcont ho i a z =
      if h : j z ∈ region (D.index i)
      then (D.weight i.val (j z) : ℂ) * a.val.val ⟨z,h⟩ (emptyVec _) else 0 := rfl

include hj in
theorem rawOne_smooth (i : D.labels)
    (a : localRelative x d n hn (slot x d n IY D j hcont ho i) 0) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF 𝓘(ℝ,ℂ) ∞ (rawOne x d n hn IY D j hcont ho i a) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  exact scalarExt_smooth x d n hn _ _ _ ((D.smooth i).comp hj)
    (localScalarEquiv x d n hn _ a).property.1 (weight_support x d n IY D j hcont ho i)

include hj in
def Hzero (a : ∀ i : D.labels, localRelative x d n hn (slot x d n IY D j hcont ho i) 0) :
    Erel x d n hn 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  classical
  refine (globalScalarEquiv x d n hn).symm ?_
  refine ⟨fun z => ∑ i, rawOne x d n hn IY D j hcont ho i (a i) z, ?_, ?_⟩
  · exact contMDiff_finsetSum (fun i _ => rawOne_smooth x d n hn IY D j hcont hj ho i (a i))
  · intro z hz
    apply Finset.sum_eq_zero
    intro i _
    rw [rawOne_readback]
    split
    · rename_i hi
      rw [localRelative_zero_of_mem_boundary x d n hn _ (a i) ⟨z,hi⟩ hz, mul_zero]
    · rfl

include hF in
theorem Hzero_original_restrict (a : Erel x d n hn 0) :
    Hzero x d n hn IY D j hcont hj ho (fun i => restrictRelative x d n hn (slot x d n IY D j hcont ho i) 0 a) = a := by
  apply (globalScalarEquiv x d n hn).injective
  apply Subtype.ext
  funext z
  change (∑ i : D.labels, rawOne x d n hn IY D j hcont ho i
      (restrictRelative x d n hn _ 0 a) z) = _
  have heach (i : D.labels) :
      rawOne x d n hn IY D j hcont ho i (restrictRelative x d n hn _ 0 a) z =
        (D.weight i.val (j z) : ℂ) * (globalScalarEquiv x d n hn a).val z := by
    change scalarExt x d n _ _ _ z = _
    by_cases hz : z ∈ slot x d n IY D j hcont ho i
    · rw [scalarExt, dite_eq_left hz, eval_restrict0]
      rfl
    · rw [scalarExt, dite_eq_right hz]
      have h0 : D.weight i.val (j z) = 0 := by
        by_contra hne
        exact hz (weight_support x d n IY D j hcont ho i (subset_closure hne))
      simp [h0]
  simp_rw [heach]
  rw [← Finset.sum_mul]
  have hu : (∑ i : D.labels, D.weight i.val (j z)) = 1 := by
    change (∑ i ∈ D.labels.attach, D.weight i.val (j z)) = 1
    rw [Finset.sum_attach D.labels (fun i => D.weight i (j z))]
    exact D.unity (j z) (hF z)
  have hc : (∑ i : D.labels, (D.weight i.val (j z) : ℂ)) = 1 := by
    exact_mod_cast hu
  rw [hc, one_mul]
end Partition

#print axioms localScalarEquiv
#print axioms globalScalarEquiv
#print axioms rawOne_readback
#print axioms Hzero_original_restrict
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02OriginalRelativeZeroReentry
