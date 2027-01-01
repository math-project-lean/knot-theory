import DR02RelativeWeightedOpenExtension

universe uRaw36

/- Source-only restriction over verified weighted9 (r502). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02RelativeWeightRestriction
open SC01 DR01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

private def inc {M : Type*} [TopologicalSpace M]
    {U V : TopologicalSpace.Opens M} (h : U ≤ V) : U → V :=
  fun z => ⟨z.val,h z.property⟩

private def squareOverlap {M : Type*} [TopologicalSpace M]
    (U V : TopologicalSpace.Opens M) : TopologicalSpace.Opens V :=
  ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩

section OrdinaryOpens
set_option backward.isDefEq.respectTransparency true
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  {U V : TopologicalSpace.Opens M}

private theorem inc_smooth (h : U ≤ V) : ContMDiff I I ∞ (inc h) :=
  (ContMDiff.subtypeVal_comp_iff V (inc h)).mp contMDiff_subtype_val

private theorem ret_smooth (b : U) :
    ContMDiffOn I I ∞ (openLift U (Subtype.val : V → M) b) (squareOverlap U V) :=
  openLift_contMDiffOn I I U (Subtype.val : V → M) b (squareOverlap U V : Set V)
    (fun _ hz => hz) contMDiff_subtype_val.contMDiffOn

private theorem inc_ret (h : U ≤ V) (b : U) (z : V) (hz : z ∈ squareOverlap U V) :
    inc h (openLift U Subtype.val b z) = z := by
  apply Subtype.ext
  exact openLift_val U Subtype.val b z hz

private theorem ret_inc (h : U ≤ V) (b z : U) :
    openLift U Subtype.val b (inc h z) = z := by
  apply Subtype.ext
  exact openLift_val U Subtype.val b (inc h z) z.property

private theorem inc_deriv_right (h : U ≤ V) (b : U) (z : V) (hz : z ∈ squareOverlap U V) :
    mfderiv I I (inc h) (openLift U Subtype.val b z) ∘SL
      mfderiv I I (openLift U (Subtype.val : V → M) b) z =
      ContinuousLinearMap.id ℝ (TangentSpace I z) := by
  have he : inc h ∘ openLift U (Subtype.val : V → M) b =ᶠ[𝓝 z] id := by
    filter_upwards [(squareOverlap U V).isOpen.mem_nhds hz] with y hy
    exact inc_ret h b y hy
  have hs := (ret_smooth I b).contMDiffAt ((squareOverlap U V).isOpen.mem_nhds hz)
  rw [← mfderiv_comp z ((inc_smooth I h).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)), he.mfderiv_eq, mfderiv_id]
  rfl
end OrdinaryOpens

section AbstractBoundary
set_option backward.isDefEq.respectTransparency false
variable {E H X E' H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace X] [ChartedSpace H X] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace B] [ChartedSpace H' B] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable [IsManifold I ∞ X] [IsManifold J ∞ B]
variable (β : B → X) (hβ : ContMDiff J I ∞ β)

private def faceOpen (hC : Continuous β) (U : TopologicalSpace.Opens X) : TopologicalSpace.Opens B :=
  ⟨β ⁻¹' (U : Set X), U.isOpen.preimage hC⟩
private theorem face_le (hC : Continuous β) {U V : TopologicalSpace.Opens X} (h : U ≤ V) :
    faceOpen β hC U ≤ faceOpen β hC V :=
  fun _ hz => h hz
private def faceIncl (hC : Continuous β) (U : TopologicalSpace.Opens X) : faceOpen β hC U → U :=
  fun b => ⟨β b.val, b.property⟩
private theorem faceIncl_smooth (U : TopologicalSpace.Opens X) :
    ContMDiff J I ∞ (faceIncl β hβ.continuous U) :=
  (ContMDiff.subtypeVal_comp_iff U (faceIncl β hβ.continuous U)).mp
    (hβ.comp contMDiff_subtype_val)
private abbrev openForms (U : TopologicalSpace.Opens X) (q : ℕ) :=
  NativeSmooth (M := U) I q
private abbrev faceForms (hC : Continuous β) (U : TopologicalSpace.Opens X) (q : ℕ) :=
  NativeSmooth (M := faceOpen β hC U) J q
private def traceOn (U : TopologicalSpace.Opens X) (q : ℕ) :
    openForms I U q →ₗ[ℂ] faceForms J β hβ.continuous U q :=
  nativeSmoothPullback I J (faceIncl_smooth I J β hβ U) q
private abbrev relForms (U : TopologicalSpace.Opens X) (q : ℕ) :=
  LinearMap.ker (traceOn I J β hβ U q)

variable {U V : TopologicalSpace.Opens X} (h : U ≤ V)
private theorem literal_trace_open_pullback_square (q : ℕ) :
    (traceOn I J β hβ U q).comp (nativeSmoothPullback I I (inc_smooth I h) q) =
      (nativeSmoothPullback J J (inc_smooth J (face_le β hβ.continuous h)) q).comp
        (traceOn I J β hβ V q) := by
  simp only [traceOn, nativeSmoothPullback_comp]

private def coreRelPull (q : ℕ) : relForms I J β hβ V q →ₗ[ℂ] relForms I J β hβ U q :=
  ((nativeSmoothPullback I I (inc_smooth I h) q).comp (relForms I J β hβ V q).subtype).codRestrict
    (relForms I J β hβ U q) (fun a => by
      change traceOn I J β hβ U q (nativeSmoothPullback I I (inc_smooth I h) q a.val) = 0
      have hh := congrArg (fun L => L a.val) (literal_trace_open_pullback_square I J β hβ h q)
      change traceOn I J β hβ U q (nativeSmoothPullback I I (inc_smooth I h) q a.val) =
        nativeSmoothPullback J J (inc_smooth J (face_le β hβ.continuous h)) q
          (traceOn I J β hβ V q a.val) at hh
      rw [hh, show traceOn I J β hβ V q a.val = 0 from a.property, map_zero])
end AbstractBoundary

section Naturality
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [TopologicalSpace X] [ChartedSpace H X] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

private abbrev pull₀ {A C : TopologicalSpace.Opens X} (h : A ≤ C) (q : ℕ) :=
  nativeSmoothPullback I I (inc_smooth I h) q

private theorem pull₀_comp {A C D : TopologicalSpace.Opens X} (h : A ≤ C) (k : C ≤ D)
    (q : ℕ) :
    (pull₀ I h q).comp (pull₀ I k q) = pull₀ I (h.trans k) q := by
  simp only [pull₀, nativeSmoothPullback_comp]

private theorem pull₀_detect {A C : TopologicalSpace.Opens X} (h : A ≤ C) (q : ℕ)
    (e f : NativeSmooth (M := C) I q) (z : A)
    (he : (pull₀ I h q e).val z = (pull₀ I h q f).val z) :
    e.val (inc h z) = f.val (inc h z) := by
  let y := inc h z
  let r : C → A := openLift A Subtype.val z
  have hy : y ∈ squareOverlap A C := z.property
  have hv : r y = z := ret_inc h z z
  have hd := inc_deriv_right I h z y hy
  change mfderiv I I (inc h) (r y) ∘SL mfderiv I I r y = _ at hd
  rw [hv] at hd
  ext v
  have he' := congrArg
    (fun Q : TangentSpace I z [⋀^Fin q]→L[ℝ] ℂ =>
      Q (fun l => mfderiv I I r y (v l))) he
  change e.val y (fun l => mfderiv I I (inc h) z (mfderiv I I r y (v l))) =
    f.val y (fun l => mfderiv I I (inc h) z (mfderiv I I r y (v l))) at he'
  have hv' : (fun l => mfderiv I I (inc h) z (mfderiv I I r y (v l))) = v := by
    funext l
    exact congrArg (fun L : E →L[ℝ] E => L (v l)) hd
  rw [hv'] at he'
  exact he'

/-- Uniqueness under restriction from only the inside readbacks and the
outside-zero data. No unfolding of either extension algorithm. -/
private theorem weighted_square
    {U V U' V' : TopologicalSpace.Opens X} (uv : U ≤ V) (vv : V' ≤ V)
    (uu : U' ≤ U) (uv' : U' ≤ V')
    (hcap : ∀ z : V', z.val ∈ U → z.val ∈ U') (q : ℕ) (ρ : V → ℝ)
    (a : NativeSmooth (M := U) I q)
    (e : NativeSmooth (M := V) I q) (e' : NativeSmooth (M := V') I q)
    (inside : ∀ z : U, (pull₀ I uv q e).val z = ρ (inc uv z) • a.val z)
    (inside' : ∀ z : U', (pull₀ I uv' q e').val z =
      ρ (inc vv (inc uv' z)) • (pull₀ I uu q a).val z)
    (outside : ∀ z : V, z.val ∉ U → e.val z = 0)
    (outside' : ∀ z : V', z.val ∉ U' → e'.val z = 0) :
    pull₀ I vv q e = e' := by
  apply Subtype.ext
  funext z
  by_cases hz : z.val ∈ U
  · let z' : U' := ⟨z.val, hcap z hz⟩
    have hz' : inc uv' z' = z := by apply Subtype.ext; rfl
    rw [← hz']
    apply pull₀_detect I uv' q _ _ z'
    have hc : pull₀ I uv' q (pull₀ I vv q e) = pull₀ I uu q (pull₀ I uv q e) := by
      change ((pull₀ I uv' q).comp (pull₀ I vv q)) e =
        ((pull₀ I uu q).comp (pull₀ I uv q)) e
      simp only [pull₀_comp]
    rw [hc, inside']
    ext v
    change (pull₀ I uv q e).val (inc uu z')
      (fun i => mfderiv I I (inc uu) z' (v i)) = _
    rw [inside]
    rfl
  · rw [outside' z (fun hu => hz (uu hu))]
    change (e.val (inc vv z)).compContinuousLinearMap _ = 0
    rw [outside _ hz]
    rfl
end Naturality

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => SC01.Filled x d n
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "β" => (Subtype.val : actualBoundary x d n hn → F)
local notation "hβ" => (actualBoundary_inclusion_smooth x d n hn)

def relPull {U V : TopologicalSpace.Opens F} (h : U ≤ V) (q : ℕ) :
    localRelative x d n hn V q →ₗ[ℂ] localRelative x d n hn U q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact coreRelPull IF IB β hβ h q

theorem relPull_comp {A C D : TopologicalSpace.Opens F} (h : A ≤ C) (k : C ≤ D) (q : ℕ) :
    (relPull x d n hn h q).comp (relPull x d n hn k q) = relPull x d n hn (h.trans k) q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  ext a : 1
  apply Subtype.ext
  exact congrArg (fun m => m a.val) (pull₀_comp IF h k q)

theorem T_restrict {U V U' V' : TopologicalSpace.Opens F} (uv : U ≤ V) (vv : V' ≤ V)
    (uu : U' ≤ U) (uv' : U' ≤ V') (cap : ∀ z : V', z.val ∈ U → z.val ∈ U')
    (ρ : V → ℝ) (hρ : letI := capFilledChartedSpace x d n hn; ContMDiff IF 𝓘(ℝ,ℝ) ∞ ρ)
    (hs : tsupport ρ ⊆ ((Subtype.val : V → F) ⁻¹' (U : Set F)))
    (hρ' : letI := capFilledChartedSpace x d n hn; ContMDiff IF 𝓘(ℝ,ℝ) ∞ (ρ ∘ inc vv))
    (hs' : tsupport (ρ ∘ inc vv) ⊆ ((Subtype.val : V' → F) ⁻¹' (U' : Set F)))
    (q : ℕ) (a : localRelative x d n hn U q) :
    relPull x d n hn vv q (T x d n hn uv ρ hρ hs q a) =
      T x d n hn uv' (ρ ∘ inc vv) hρ' hs' q (relPull x d n hn uu q a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  apply Subtype.ext
  exact weighted_square IF uv vv uu uv' cap q ρ a.val _ _
    (T_on_U x d n hn uv ρ hρ hs q a)
    (T_on_U x d n hn uv' (ρ ∘ inc vv) hρ' hs' q (relPull x d n hn uu q a))
    (fun z hz => T_outside x d n hn uv ρ hρ hs q a z (fun h => hz (hs h)))
    (fun z hz => T_outside x d n hn uv' (ρ ∘ inc vv) hρ' hs' q
      (relPull x d n hn uu q a) z (fun h => hz (hs' h)))

section ActualLabels
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => (rawSelected x d n hn raw)
local notation "j" => inclusion (actualBoundary x d n hn) true
attribute [local irreducible] rawSelected

private theorem mem_actual_W (s : Finset (P).partition.labels) (z : F) :
    z ∈ W x d n hn raw s ↔
      ∀ i ∈ s, j z ∈ (P).S ((P).partition.index i).val := by
  constructor
  · intro hz i hi
    exact mem_iInter₂.mp hz i hi
  · intro h
    exact mem_iInter₂.mpr h

theorem actual_W_anti {s t : Finset (P).partition.labels} (hst : s ⊆ t) :
    W x d n hn raw t ≤ W x d n hn raw s := by
  intro z hz
  exact (mem_actual_W x d n hn raw s z).mpr
    (fun i hi => (mem_actual_W x d n hn raw t z).mp hz i (hst hi))

theorem actual_W_insert_inter {s t : Finset (P).partition.labels} (hst : s ⊆ t)
    (i : (P).partition.labels) :
    W x d n hn raw (insert i t) = W x d n hn raw t ⊓ W x d n hn raw (insert i s) := by
  ext z
  change z ∈ W x d n hn raw (insert i t) ↔
    z ∈ W x d n hn raw t ∧ z ∈ W x d n hn raw (insert i s)
  simp only [mem_actual_W, Finset.mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨hi,ht⟩
    exact ⟨ht,hi,fun a ha => ht a (hst ha)⟩
  · rintro ⟨ht,hi,_⟩
    exact ⟨hi,ht⟩

private theorem actual_slot_support (i : (P).partition.labels) (s : Finset (P).partition.labels)
    (z : W x d n hn raw s)
    (hz : z ∈ tsupport (fun y : W x d n hn raw s => (P).partition.weight i.val (j y.val))) :
    z.val ∈ W x d n hn raw (insert i s) := by
  letI := capFilledChartedSpace x d n hn
  letI := (actualGC01Data x d n hn).atlas
  have hj : Continuous (fun y : W x d n hn raw s => j y.val) :=
    (actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn)).continuous.comp continuous_subtype_val
  have hc : tsupport (fun y : W x d n hn raw s => (P).partition.weight i.val (j y.val)) ⊆
      (fun y : W x d n hn raw s => j y.val) ⁻¹' tsupport ((P).partition.weight i.val) :=
    closure_minimal (fun _ hy => subset_closure hy) (isClosed_closure.preimage hj)
  apply (mem_actual_W x d n hn raw _ _).mpr
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact (P).partition.subordinate a (hc hz)
  · exact (mem_actual_W x d n hn raw s z.val).mp z.property a ha'

set_option maxHeartbeats 550000 in
/-- Original one-cell maps commute with restriction between the same literal GC12 cells. -/
theorem actual_oneCell_restrict {s t : Finset (P).partition.labels} (hst : s ⊆ t)
    (i : (P).partition.labels) (q : ℕ)
    (a : localRelative x d n hn (W x d n hn raw (insert i s)) q) :
    relPull x d n hn (actual_W_anti x d n hn raw hst) q
        (actualOneCell x d n hn raw i s q a) =
      actualOneCell x d n hn raw i t q
        (relPull x d n hn (actual_W_anti x d n hn raw (Finset.insert_subset_insert i hst)) q a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let uv := actual_W_anti x d n hn raw (Finset.subset_insert i s)
  let vv := actual_W_anti x d n hn raw hst
  let uu := actual_W_anti x d n hn raw (Finset.insert_subset_insert i hst)
  let uv' := actual_W_anti x d n hn raw (Finset.subset_insert i t)
  let ρ := fun z : W x d n hn raw s => (P).partition.weight i.val (j z.val)
  have hc : ∀ z : W x d n hn raw t, z.val ∈ W x d n hn raw (insert i s) →
      z.val ∈ W x d n hn raw (insert i t) := by
    intro z hz
    rw [actual_W_insert_inter x d n hn raw hst i]
    exact ⟨z.property,hz⟩
  let a' := relPull x d n hn uu q a
  apply Subtype.ext
  exact weighted_square IF uv vv uu uv' hc q ρ a.val _ _
    (actualOneCell_inside x d n hn raw i s q a)
    (actualOneCell_inside x d n hn raw i t q a')
    (fun z hz => actualOneCell_outside x d n hn raw i s q a z
      (fun hs => hz (actual_slot_support x d n hn raw i s z hs)))
    (fun z hz => actualOneCell_outside x d n hn raw i t q a' z
      (fun hs => hz (actual_slot_support x d n hn raw i t z hs)))
end ActualLabels

#print axioms relPull_comp
#print axioms T_restrict
#print axioms actual_W_insert_inter
#print axioms actual_oneCell_restrict
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02RelativeWeightRestriction
