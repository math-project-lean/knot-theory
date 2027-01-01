import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! C0306-047 / analytic:I01. SOURCE ONLY, NOT ELABORATED.
Actual family-based compact full-native cores. Support witnesses live in a
proposition, not in the carrier: two elements with identical local fields
are identical, regardless of the compact set used to prove support.
This establishes linear core carriers. It does not assert density, nonzero
sections, regular-chart evaluation surjectivity, norm comparison or a domain.
The regular-chart constructor below uses actual regular coordinate/frame
readouts and a stock finite-dimensional bump, not an evaluation axiom.
-/
open scoped ContDiff Topology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactCore

universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
variable (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

abbrev RawFamily := ∀ i, A.Model → F i

/-- Smoothness is on the FULL open uniformizer, including its axis. -/
def Smooth (s : RawFamily A F) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (s i) (A.domain i)

/-- EVERY supplied deck action and EVERY actual overlap arrow is tested.
No chosen point in an orbit and no generic coarse-axis fibre is used. -/
def Compatible (R : NativeLinearTransport A F) (s : RawFamily A F) : Prop :=
  (∀ i g x, x ∈ A.domain i →
    s i (A.deck i g x) = R.deck i g x (s i x)) ∧
  (∀ a x, x ∈ A.arrowDomain a →
    s (A.targetChart a) (A.arrow a x) = R.overlap a x (s (A.sourceChart a) x))

/-- Canonical extension by zero outside each open uniformizer. This removes
spurious equality data outside the domains while demanding smoothness only
INSIDE the actual full uniformizer. -/
def ZeroOutside (s : RawFamily A F) : Prop :=
  ∀ i x, x ∉ A.domain i → s i x = 0

/-- ONE compact subset of the SAME M supports the complete chart family.
Values outside chart domains are immaterial; this is not compactness of each
chart representative considered on its arbitrary global extension. -/
def CompactlySupported (s : RawFamily A F) : Prop :=
  ∃ K : Set M, IsCompact K ∧
    ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → s i x = 0

variable {A F}

theorem smooth_zero : Smooth A F (0 : RawFamily A F) := by
  intro i
  exact contDiffOn_const

theorem smooth_add {s t : RawFamily A F}
    (hs : Smooth A F s) (ht : Smooth A F t) : Smooth A F (s+t) := by
  intro i
  exact (hs i).add (ht i)

theorem smooth_smul (c : ℝ) {s : RawFamily A F}
    (hs : Smooth A F s) : Smooth A F (c • s) := by
  intro i
  exact contDiffOn_const.smul (hs i)

theorem compatible_zero (R : NativeLinearTransport A F) :
    Compatible A F R (0 : RawFamily A F) := by
  constructor
  · intro i g x hx
    exact (R.deck i g x).map_zero.symm
  · intro a x hx
    exact (R.overlap a x).map_zero.symm

theorem compatible_add (R : NativeLinearTransport A F)
    {s t : RawFamily A F} (hs : Compatible A F R s)
    (ht : Compatible A F R t) : Compatible A F R (s+t) := by
  constructor
  · intro i g x hx
    change s i (A.deck i g x) + t i (A.deck i g x) =
      R.deck i g x (s i x + t i x)
    rw [hs.1 i g x hx, ht.1 i g x hx, map_add]
  · intro a x hx
    change s (A.targetChart a) (A.arrow a x) +
        t (A.targetChart a) (A.arrow a x) =
      R.overlap a x (s (A.sourceChart a) x + t (A.sourceChart a) x)
    rw [hs.2 a x hx, ht.2 a x hx, map_add]

theorem compatible_smul (R : NativeLinearTransport A F) (c : ℝ)
    {s : RawFamily A F} (hs : Compatible A F R s) :
    Compatible A F R (c • s) := by
  constructor
  · intro i g x hx
    change c • s i (A.deck i g x) = R.deck i g x (c • s i x)
    rw [hs.1 i g x hx, map_smul]
  · intro a x hx
    change c • s (A.targetChart a) (A.arrow a x) =
      R.overlap a x (c • s (A.sourceChart a) x)
    rw [hs.2 a x hx, map_smul]

theorem compactlySupported_zero :
    CompactlySupported A F (0 : RawFamily A F) := by
  refine ⟨∅, isCompact_empty, ?_⟩
  intro i x hx hK
  rfl

theorem compactlySupported_add {s t : RawFamily A F}
    (hs : CompactlySupported A F s) (ht : CompactlySupported A F t) :
    CompactlySupported A F (s+t) := by
  obtain ⟨K,hK,hsK⟩ := hs
  obtain ⟨L,hL,htL⟩ := ht
  refine ⟨K ∪ L,hK.union hL,?_⟩
  intro i x hx hKL
  have hxK : A.projection i x ∉ K := fun h => hKL (Or.inl h)
  have hxL : A.projection i x ∉ L := fun h => hKL (Or.inr h)
  change s i x + t i x = 0
  rw [hsK i x hx hxK,htL i x hx hxL,add_zero]

theorem compactlySupported_smul (c : ℝ) {s : RawFamily A F}
    (hs : CompactlySupported A F s) : CompactlySupported A F (c • s) := by
  obtain ⟨K,hK,hsK⟩ := hs
  refine ⟨K,hK,?_⟩
  intro i x hx hKx
  change c • s i x = 0
  rw [hsK i x hx hKx,smul_zero]

variable (A F)

/-- The actual compact core is a submodule of the actual local-field
family. Smoothness, equivariance, overlap and one common compact support
are all enforced; no support witness is part of the data identity. -/
def submodule (R : NativeLinearTransport A F) : Submodule ℝ (RawFamily A F) where
  carrier := {s | Smooth A F s ∧ Compatible A F R s ∧
    CompactlySupported A F s ∧ ZeroOutside A F s}
  zero_mem' := ⟨smooth_zero,compatible_zero R,compactlySupported_zero,by
    intro i x hx; rfl⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨smooth_add hs.1 ht.1,compatible_add R hs.2.1 ht.2.1,
      compactlySupported_add hs.2.2.1 ht.2.2.1,?_⟩
    intro i x hx
    change s i x + t i x = 0
    rw [hs.2.2.2 i x hx,ht.2.2.2 i x hx,add_zero]
  smul_mem' := by
    intro c s hs
    refine ⟨smooth_smul c hs.1,compatible_smul R c hs.2.1,
      compactlySupported_smul c hs.2.2.1,?_⟩
    intro i x hx
    change c • s i x = 0
    rw [hs.2.2.2 i x hx,smul_zero]

abbrev Core (R : NativeLinearTransport A F) := submodule A F R

variable {A F} {R : NativeLinearTransport A F}

@[ext] theorem ext {s t : Core A F R}
    (h : ∀ i x, s.val i x = t.val i x) : s = t := by
  apply Subtype.ext
  funext i x
  exact h i x

/-- Equality only on the actual chart domains is sufficient. -/
theorem ext_on {s t : Core A F R}
    (h : ∀ i x, x ∈ A.domain i → s.val i x = t.val i x) : s = t := by
  apply ext
  intro i x
  by_cases hx : x ∈ A.domain i
  · exact h i x hx
  · rw [s.property.2.2.2 i x hx,t.property.2.2.2 i x hx]

theorem core_smooth (s : Core A F R) : Smooth A F s.val := s.property.1

theorem core_compatible (s : Core A F R) : Compatible A F R s.val :=
  s.property.2.1

theorem core_compactlySupported (s : Core A F R) : CompactlySupported A F s.val :=
  s.property.2.2.1

@[simp] theorem add_apply (s t : Core A F R) (i : A.Chart) (x : A.Model) :
    (s+t).val i x = s.val i x + t.val i x := rfl

@[simp] theorem smul_apply (c : ℝ) (s : Core A F R) (i : A.Chart) (x : A.Model) :
    (c • s).val i x = c • s.val i x := rfl

/-- Explicit constructor: its arguments are the four defining properties
of THIS section. It is not an assumption that every family has them. -/
def ofFamily (s : RawFamily A F) (hsm : Smooth A F s)
    (htr : Compatible A F R s) (K : Set M) (hK : IsCompact K)
    (hsupp : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → s i x = 0)
    (hzero : ZeroOutside A F s) :
    Core A F R := ⟨s,hsm,htr,⟨K,hK,hsupp⟩,hzero⟩

@[simp] theorem ofFamily_val (s : RawFamily A F) (hsm : Smooth A F s)
    (htr : Compatible A F R s) (K : Set M) (hK : IsCompact K)
    (hsupp : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → s i x = 0)
    (hzero : ZeroOutside A F s) :
    (ofFamily s hsm htr K hK hsupp hzero).val = s := rfl

end NativeCompactCore

namespace ActualNativeCores
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
variable (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V)

/-- The source fibre is literally the ordered degree-one tensor fibre. -/
abbrev Source (R : NativeOrderedTensorData A V B 1) :=
  NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 1 (V i)) R.toNativeLinearTransport

/-- The scalar target is the coefficient-valued degree-zero tensor. -/
abbrev Scalar (R : NativeOrderedTensorData A V B 0) :=
  NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 0 (V i)) R.toNativeLinearTransport

/-- The two-form core is alternating BEFORE imposing self-duality. -/
abbrev TwoForm (R : NativeAlternatingTensorData A V B 2) :=
  NativeCompactCore.Core A (fun i => NativeAlternating A.dimension 2 (V i)) R.toNativeLinearTransport

variable (R : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)

/-- Self-duality holds on every FULL uniformizer, not just away from axes. -/
def selfDualSubmodule : Submodule ℝ (TwoForm A V B R) where
  carrier := {s | ∀ i x, x ∈ A.domain i → H.star i x (s.val i x) = s.val i x}
  zero_mem' := by
    intro i x hx
    exact (H.star i x).map_zero
  add_mem' := by
    intro s t hs ht i x hx
    change H.star i x (s.val i x + t.val i x) = s.val i x + t.val i x
    rw [map_add,hs i x hx,ht i x hx]
  smul_mem' := by
    intro c s hs i x hx
    change H.star i x (c • s.val i x) = c • s.val i x
    rw [map_smul,hs i x hx]

abbrev SelfDual := selfDualSubmodule A V B R H

/-- The genuine scalar-plus-SD target; never arbitrary ordered sixteen
slots. A common compact support is obtained by the union of the two witnesses. -/
abbrev Target (R0 : NativeOrderedTensorData A V B 0) :=
  Scalar A V B R0 × SelfDual A V B R H

theorem target_common_compact_support (R0 : NativeOrderedTensorData A V B 0)
    (s : Target A V B R H R0) :
    ∃ K : Set M, IsCompact K ∧ ∀ i x, x ∈ A.domain i →
      A.projection i x ∉ K → s.1.val i x = 0 ∧ s.2.val.val i x = 0 := by
  obtain ⟨K,hK,h0⟩ := NativeCompactCore.core_compactlySupported s.1
  obtain ⟨L,hL,h2⟩ := NativeCompactCore.core_compactlySupported s.2.val
  refine ⟨K ∪ L,hK.union hL,?_⟩
  intro i x hx hKL
  exact ⟨h0 i x hx (fun h => hKL (Or.inl h)),
    h2 i x hx (fun h => hKL (Or.inr h))⟩

end ActualNativeCores

namespace NativeCompactCore
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M} {F : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable {R : NativeLinearTransport A F} (P : NativeRegularCoordinateData A)
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (L : NativeRegularFrameData A P F R W)

/-- Actual frame times an ordinary regular-coordinate scalar bump,
canonically extended by zero. No value on an isotropy axis is prescribed. -/
def regularFamily (f : A.Model → ℝ) (w : W) : RawFamily A F := by
  classical
  exact fun i x => if hx : x ∈ A.domain i then
    if hp : A.projection i x ∈ P.base then
      f (P.fromBase (A.projection i x)) • L.frame i x w
    else 0 else 0

private theorem regularFamily_zero_of_not_image
    (f : A.Model → ℝ) (w : W) (i : A.Chart) (x : A.Model)
    (hx : A.projection i x ∉ P.toBase '' tsupport f) :
    regularFamily P L f w i x = 0 := by
  classical
  by_cases hu : x ∈ A.domain i
  · by_cases hp : A.projection i x ∈ P.base
    · have hf : f (P.fromBase (A.projection i x)) = 0 := by
        by_contra hn
        have ht : P.fromBase (A.projection i x) ∈ tsupport f :=
          subset_tsupport f hn
        exact hx ⟨_,ht,P.right_inv _ hp⟩
      simp only [regularFamily,dif_pos hu,dif_pos hp,hf,zero_smul]
    · simp only [regularFamily,dif_pos hu,dif_neg hp]
  · simp only [regularFamily,dif_neg hu]

theorem regularFamily_compatible (f : A.Model → ℝ) (w : W) :
    Compatible A F R (regularFamily P L f w) := by
  classical
  constructor
  · intro i g x hx
    have hg := A.deck_mem i g x hx
    have hproj := A.deck_projection i g x hx
    by_cases hp : A.projection i x ∈ P.base
    · have hxP : x ∈ P.liftedDomain i := by rw [P.liftedDomain_eq]; exact ⟨hx,hp⟩
      have hgp : A.projection i (A.deck i g x) ∈ P.base := by simpa only [hproj] using hp
      simp only [regularFamily,dif_pos hx,dif_pos hg,dif_pos hp,dif_pos hgp]
      rw [hproj,L.deck i g x hxP w,map_smul]
    · have hgp : A.projection i (A.deck i g x) ∉ P.base := by simpa only [hproj] using hp
      simp only [regularFamily,dif_pos hx,dif_pos hg,dif_neg hp,dif_neg hgp,map_zero]
  · intro a x hx
    have hs := A.arrowDomain_subset a hx
    have ht := A.arrow_mem a x hx
    have hproj := A.arrow_projection a x hx
    by_cases hp : A.projection (A.sourceChart a) x ∈ P.base
    · have htp : A.projection (A.targetChart a) (A.arrow a x) ∈ P.base := by simpa only [hproj] using hp
      simp only [regularFamily,dif_pos hs,dif_pos ht,dif_pos hp,dif_pos htp]
      rw [hproj,L.overlap a x hx hp w,map_smul]
    · have htp : A.projection (A.targetChart a) (A.arrow a x) ∉ P.base := by simpa only [hproj] using hp
      simp only [regularFamily,dif_pos hs,dif_pos ht,dif_neg hp,dif_neg htp,map_zero]

/-- Smoothness of the actual zero extension is proved locally. Outside the
compact image of the bump support, the family is identically zero in a
neighborhood; hence no false smoothness of a sharp boundary cutoff is used. -/
theorem regularFamily_smooth (f : A.Model → ℝ) (w : W)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ P.model) : Smooth A F (regularFamily P L f w) := by
  classical
  let K : Set M := P.toBase '' tsupport f
  have hK : IsCompact K := hc.image_of_continuousOn (P.toBase_continuous.mono hsub)
  have hKbase : K ⊆ P.base := by
    rintro p ⟨y,hy,rfl⟩
    exact P.toBase_mem y (hsub hy)
  intro i x hx
  by_cases hp : A.projection i x ∈ P.base
  · have hxP : x ∈ P.liftedDomain i := by rw [P.liftedDomain_eq]; exact ⟨hx,hp⟩
    have hcoord : ContDiffAt ℝ ∞ (fun y => P.fromBase (A.projection i y)) x :=
      (P.liftedCoordinate_smooth i).contDiffAt (P.liftedDomain_open i |>.mem_nhds hxP)
    have hframe : ContDiffAt ℝ ∞ (fun y => (L.frame i y).toContinuousLinearMap) x :=
      (L.smooth i).contDiffAt (P.liftedDomain_open i |>.mem_nhds hxP)
    have hcalc : ContDiffAt ℝ ∞
        (fun y => f (P.fromBase (A.projection i y)) • L.frame i y w) x :=
      (hf.contDiffAt.comp x hcoord).smul (hframe.clm_apply contDiffAt_const)
    have heq : (fun y => f (P.fromBase (A.projection i y)) • L.frame i y w)
        =ᶠ[𝓝 x] regularFamily P L f w i := by
      filter_upwards [P.liftedDomain_open i |>.mem_nhds hxP] with y hy
      rw [P.liftedDomain_eq] at hy
      simp only [regularFamily,dif_pos hy.1,dif_pos hy.2]
    exact (hcalc.congr_of_eventuallyEq heq.symm).contDiffWithinAt
  · have hxK : A.projection i x ∉ K := fun h => hp (hKbase h)
    have hproj : ContinuousAt (A.projection i) x :=
      (A.projection_continuous i).continuousAt ((A.domain_open i).mem_nhds hx)
    have hn : {y | A.projection i y ∉ K} ∈ 𝓝 x :=
      hproj.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)
    have heq : (fun _ : A.Model => (0 : F i)) =ᶠ[𝓝 x] regularFamily P L f w i := by
      filter_upwards [hn] with y hy
      exact (regularFamily_zero_of_not_image P L f w i y hy).symm
    exact (contDiffAt_const.congr_of_eventuallyEq heq.symm).contDiffWithinAt

/-- Construct the core from a real smooth compact bump inside the actual
regular-coordinate domain. This is a proved constructor, not a Data field. -/
def ofRegularBump (f : A.Model → ℝ) (w : W)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ P.model) : Core A F R := by
  classical
  refine ofFamily (regularFamily P L f w) (regularFamily_smooth P L f w hf hc hsub)
    (regularFamily_compatible P L f w) (P.toBase '' tsupport f)
    (hc.image_of_continuousOn (P.toBase_continuous.mono hsub)) ?_ ?_
  · intro i x hx hK
    exact regularFamily_zero_of_not_image P L f w i x hK
  · intro i x hx
    simp only [regularFamily,dif_neg hx]

theorem ofRegularBump_value (f : A.Model → ℝ) (w : W)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ P.model) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (hp : A.projection i x ∈ P.base) :
    (ofRegularBump P L f w hf hc hsub).val i x =
      f (P.fromBase (A.projection i x)) • L.frame i x w := by
  classical
  simp only [ofRegularBump,ofFamily,regularFamily,dif_pos hx,dif_pos hp]

include L in
/-- The prescribed REGULAR fibre value is constructed using a stock bump.
No arbitrary value on an axis fibre, no Hilbert evaluation and no ambient-Lp
surjectivity occurs. The frame model and underlying M remain literal. -/
theorem exists_regular_value (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (hp : A.projection i x ∈ P.base) (v : F i) :
    ∃ s : Core A F R, s.val i x = v ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ P.base ∧
        ∀ j y, y ∈ A.domain j → A.projection j y ∉ K → s.val j y = 0 := by
  classical
  let c := P.fromBase (A.projection i x)
  have hcmodel : c ∈ P.model := P.fromBase_mem _ hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp P.model_open c hcmodel
  let f : ContDiffBump c :=
    { rIn := r/4
      rOut := r/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsub : tsupport f ⊆ P.model := by
    rw [f.tsupport_eq]
    intro y hy
    apply hball
    have hy' : dist y c ≤ r/2 := hy
    have hlt : dist y c < r := by linarith
    exact hlt
  let w := (L.frame i x).symm v
  let s := ofRegularBump P L f w f.contDiff f.hasCompactSupport hsub
  refine ⟨s,?_,P.toBase '' tsupport f,?_,?_,?_⟩
  · rw [ofRegularBump_value P L f w f.contDiff f.hasCompactSupport hsub i x hx hp]
    have hfc : f c = 1 := f.one_of_mem_closedBall (by simp [f]; positivity)
    change f c • L.frame i x ((L.frame i x).symm v) = v
    rw [hfc,one_smul,ContinuousLinearEquiv.apply_symm_apply]
  · exact f.hasCompactSupport.image_of_continuousOn (P.toBase_continuous.mono hsub)
  · rintro p ⟨y,hy,rfl⟩
    exact P.toBase_mem y (hsub hy)
  · intro j y hy hK
    exact regularFamily_zero_of_not_image P L f w j y hK

end NativeCompactCore


namespace ActualNativeCores
universe u v
variable {M : Type u} [TopologicalSpace M]
variable {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V} {R : NativeAlternatingTensorData A V B 2}
variable (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B R H)

/-- The actual pointwise star preserves the FULL smooth compact core.
This proof uses geometry's pointwise naturality, not a completed-domain law. -/
def starCore (s : TwoForm A V B R) : TwoForm A V B R := by
  let f : NativeCompactCore.RawFamily A (fun i => NativeAlternating A.dimension 2 (V i)) :=
    fun i x => H.star i x (s.val i x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (H.smooth i).clm_apply (NativeCompactCore.core_smooth s i)
  · constructor
    · intro i g x hx
      change H.star i (A.deck i g x) (s.val i (A.deck i g x)) = _
      rw [(NativeCompactCore.core_compatible s).1 i g x hx]
      exact HL.deck i g x hx (s.val i x)
    · intro a x hx
      change H.star (A.targetChart a) (A.arrow a x)
        (s.val (A.targetChart a) (A.arrow a x)) = _
      rw [(NativeCompactCore.core_compatible s).2 a x hx]
      exact HL.overlap a x hx (s.val (A.sourceChart a) x)
  · obtain ⟨K,hK,hsK⟩ := NativeCompactCore.core_compactlySupported s
    refine ⟨K,hK,?_⟩
    intro i x hx hKx
    change H.star i x (s.val i x) = 0
    rw [hsK i x hx hKx,map_zero]
  · intro i x hx
    change H.star i x (s.val i x) = 0
    rw [s.property.2.2.2 i x hx,map_zero]

@[simp] theorem starCore_apply (s : TwoForm A V B R) (i : A.Chart) (x : A.Model) :
    (starCore H HL s).val i x = H.star i x (s.val i x) := rfl

/-- Linear smooth SD projection; one half, not a changed pairing. -/
def projectSelfDual (s : TwoForm A V B R) : SelfDual A V B R H := by
  refine ⟨(1/2 : ℝ) • (s + starCore H HL s),?_⟩
  intro i x hx
  change H.star i x ((1/2 : ℝ) • (s.val i x + H.star i x (s.val i x))) =
    (1/2 : ℝ) • (s.val i x + H.star i x (s.val i x))
  rw [map_smul,map_add,H.involution i x hx]
  rw [add_comm (H.star i x (s.val i x)) (s.val i x)]

@[simp] theorem projectSelfDual_apply (s : TwoForm A V B R) (i : A.Chart) (x : A.Model) :
    (projectSelfDual H HL s).val.val i x =
      (1/2 : ℝ) • (s.val i x + H.star i x (s.val i x)) := rfl

theorem projectSelfDual_preserves_support (s : TwoForm A V B R) (K : Set M)
    (h : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → s.val i x = 0) :
    ∀ i x, x ∈ A.domain i → A.projection i x ∉ K →
      (projectSelfDual H HL s).val.val i x = 0 := by
  intro i x hx hK
  rw [projectSelfDual_apply,h i x hx hK,map_zero,add_zero,smul_zero]

variable [T2Space M] (P : NativeRegularCoordinateData A)
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (L : NativeRegularFrameData A P
  (fun i => NativeAlternating A.dimension 2 (V i)) R.toNativeLinearTransport W)

include HL L in
/-- Prescribe an actual SELF-DUAL regular fibre value, rather than silently
using an arbitrary sixteen-slot two-tensor. The projection keeps the support. -/
theorem exists_regular_selfDual_value (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (hp : A.projection i x ∈ P.base)
    (v : NativeAlternating A.dimension 2 (V i)) (hv : H.star i x v = v) :
    ∃ s : SelfDual A V B R H, s.val.val i x = v ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ P.base ∧
        ∀ j y, y ∈ A.domain j → A.projection j y ∉ K → s.val.val j y = 0 := by
  obtain ⟨t,ht,K,hK,hKB,htK⟩ := NativeCompactCore.exists_regular_value P L i x hx hp v
  refine ⟨projectSelfDual H HL t,?_,K,hK,hKB,?_⟩
  · rw [projectSelfDual_apply,ht,hv]
    rw [← two_smul ℝ v,smul_smul]
    norm_num
  · exact projectSelfDual_preserves_support H HL t K htK


include HL L in
/-- The two genuine target components share ONE compact support inside the
regular patch, with exactly the two requested fibre values. -/
theorem exists_regular_target_value
    (R0 : NativeOrderedTensorData A V B 0)
    {W0 : Type v} [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    (L0 : NativeRegularFrameData A P (fun i => NativeOrdered A.dimension 0 (V i))
      R0.toNativeLinearTransport W0)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (hp : A.projection i x ∈ P.base)
    (v0 : NativeOrdered A.dimension 0 (V i))
    (v2 : NativeAlternating A.dimension 2 (V i)) (hv2 : H.star i x v2 = v2) :
    ∃ s : Target A V B R H R0,
      s.1.val i x = v0 ∧ s.2.val.val i x = v2 ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ P.base ∧
        ∀ j y, y ∈ A.domain j → A.projection j y ∉ K →
          s.1.val j y = 0 ∧ s.2.val.val j y = 0 := by
  obtain ⟨s0,h0,K0,hK0,hK0B,hs0⟩ :=
    NativeCompactCore.exists_regular_value P L0 i x hx hp v0
  obtain ⟨s2,h2,K2,hK2,hK2B,hs2⟩ :=
    exists_regular_selfDual_value H HL P L i x hx hp v2 hv2
  refine ⟨(s0,s2),h0,h2,K0 ∪ K2,hK0.union hK2,?_,?_⟩
  · intro p hpK
    exact hpK.elim (fun h => hK0B h) (fun h => hK2B h)
  · intro j y hy hK
    exact ⟨hs0 j y hy (fun h => hK (Or.inl h)),
      hs2 j y hy (fun h => hK (Or.inr h))⟩

end ActualNativeCores

end KnotHolonomy.ContractRevision20261117.SourceForward0306
