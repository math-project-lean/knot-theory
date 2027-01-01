import P053E29OriginalLocalQuotientCoefficients
import P053E29OriginalNativeSigned
import P053E29OriginalFiniteOrbitProper

/-! Exact local quotient core correspondence. Both sides have the same
true chart values. The physical atlas's global-deck-labelled arrows encode
the original P037 global signed condition, including all tensor slots. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationLocalCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043LocalQuotientAtlas

universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  {X : Type v} [TopologicalSpace X] (D : CoverData I C base X)

local notation "A0" => ofDiffeomorphicCover I C D.chart_cover
local notation "A" => atlas I C base D
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "T" => signedTransport x d S hS hAb anchor D26
local notation "R0" q => nativeOrdered x d S hS hAb anchor A0 q
local notation "R" q => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I C base D q

abbrev CoverCore (q : ℕ) := OrderedCore x d S hS hAb anchor I C D.chart_cover q
abbrev QuotientCore (q : ℕ) := NativeCompactCore.Core A
  (fun _=>NativeOrdered m q V) (R q).toNativeLinearTransport

variable {q : ℕ}

def SignedCore : Submodule ℝ (CoverCore x d S hS hAb anchor I C base D q) where
  carrier := {s | OrderedSigned x d S hS hAb anchor D26 I C D.chart_cover base s}
  zero_mem' := by
    intro k i j z hz v
    change (0 : V)=T k 0
    exact (map_zero _).symm
  add_mem' := by
    intro s t hs ht k i j z hz v
    change s.val j (changeMap I C base k i j z)
        (fun a=>fderiv ℝ (changeMap I C base k i j) z (v a))+
      t.val j (changeMap I C base k i j z)
        (fun a=>fderiv ℝ (changeMap I C base k i j) z (v a))=T k (s.val i z v+t.val i z v)
    rw [map_add]
    exact congrArg₂ (fun a b=>a+b) (hs k i j z hz v) (ht k i j z hz v)
  smul_mem' := by
    intro c s hs k i j z hz v
    change c • s.val j (changeMap I C base k i j z)
        (fun a=>fderiv ℝ (changeMap I C base k i j) z (v a))=T k (c • s.val i z v)
    rw [map_smul]
    exact congrArg (fun a=>c • a) (hs k i j z hz v)

/-- The same original finite projection is proper; no support hypothesis is added. -/
theorem projection_proper : IsProperMap D.projection :=
  P043RotationFiniteOrbitProper.proper (fun k=>(base k).toHomeomorph) D.projection
    D.projection_continuous D.projection_open D.projection_surjective D.global_fibres

def toQuotient (s : SignedCore x d S hS hAb anchor D26 I C base D (q:=q)) :
    QuotientCore x d S hS hAb anchor D26 I C base D q := by
  let K := (NativeCompactCore.core_compactlySupported s.val).choose
  have hK := (NativeCompactCore.core_compactlySupported s.val).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s.val).choose_spec.2
  refine NativeCompactCore.ofFamily s.val.val (NativeCompactCore.core_smooth s.val) ?_
    (D.projection '' K) (hK.image D.projection_continuous) ?_ s.val.property.2.2.2
  · constructor
    · intro i k z hz
      have hz' : z∈(changeMap I C base (D.localIndex i k) i i).source :=
        (local_source I C base D i k).symm ▸ hz
      apply ContinuousMultilinearMap.ext
      intro v
      change s.val.val i (changeMap I C base (D.localIndex i k) i i z) v=
        ((R q).deck i k z (s.val.val i z)) v
      rw [(R q).deck_apply i k z hz]
      have h := s.property (D.localIndex i k) i i z hz'
        (fun a=>(changeDerivative I C base (D.localIndex i k) i i z).symm (v a))
      have hd := changeDerivative_eq I C base (D.localIndex i k) i i z hz'
      rw [fderivWithin_of_isOpen (changeMap I C base (D.localIndex i k) i i).open_source hz'] at hd
      rw [←hd] at h
      change s.val.val i (changeMap I C base (D.localIndex i k) i i z) v=
        T (D.localIndex i k) (s.val.val i z
          (fun a=>(changeDerivative I C base (D.localIndex i k) i i z).symm (v a)))
      simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h
    · intro ar z hz
      apply ContinuousMultilinearMap.ext
      intro v
      change s.val.val ar.target (changeMap I C base ar.shift ar.source ar.target z) v=
        ((R q).overlap ar z (s.val.val ar.source z)) v
      rw [(R q).overlap_apply ar z hz]
      have h := s.property ar.shift ar.source ar.target z hz
        (fun a=>(changeDerivative I C base ar.shift ar.source ar.target z).symm (v a))
      have hd := changeDerivative_eq I C base ar.shift ar.source ar.target z hz
      rw [fderivWithin_of_isOpen (changeMap I C base ar.shift ar.source ar.target).open_source hz] at hd
      rw [←hd] at h
      change s.val.val ar.target (changeMap I C base ar.shift ar.source ar.target z) v=
        T ar.shift (s.val.val ar.source z
          (fun a=>(changeDerivative I C base ar.shift ar.source ar.target z).symm (v a)))
      simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h
  · intro i z hz hp
    exact hzero i z hz (fun h=>hp ⟨(C i).symm z,h,rfl⟩)

@[simp] theorem toQuotient_read (s : SignedCore x d S hS hAb anchor D26 I C base D (q:=q))
    (i : ι) (z : NativeE m) :
    (toQuotient x d S hS hAb anchor D26 I C base D s).val i z=s.val.val i z := rfl

theorem quotient_signed (s : QuotientCore x d S hS hAb anchor D26 I C base D q)
    (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z∈(changeMap I C base k i j).source) (v : Fin q→ NativeE m) :
    s.val j (changeMap I C base k i j z)
        (fun a=>fderiv ℝ (changeMap I C base k i j) z (v a))=T k (s.val i z v) := by
  let ar : (A).Arrow := ⟨i,j,k⟩
  have h := congrArg (fun U=>U (fun a=>(changeDerivative I C base k i j z) (v a)))
    ((NativeCompactCore.core_compatible s).2 ar z hz)
  change s.val j (changeMap I C base k i j z)
      (fun a=>(changeDerivative I C base k i j z) (v a))=
    ((R q).overlap ar z (s.val i z))
      (fun a=>(changeDerivative I C base k i j z) (v a)) at h
  rw [(R q).overlap_apply ar z hz] at h
  change s.val j (changeMap I C base k i j z)
      (fun a=>(changeDerivative I C base k i j z) (v a))=
    T k (s.val i z (fun a=>(changeDerivative I C base k i j z).symm
      ((changeDerivative I C base k i j z) (v a)))) at h
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hd := changeDerivative_eq I C base k i j z hz
  rw [fderivWithin_of_isOpen (changeMap I C base k i j).open_source hz] at hd
  change s.val j (changeMap I C base k i j z)
      (fun a=>(changeDerivative I C base k i j z).toContinuousLinearMap (v a))=T k (s.val i z v) at h
  rw [hd] at h
  exact h

include D in
theorem zero_change (i j : ι) :
    (changeMap I C base 0 i j : NativeE m→ NativeE m)=overlap I C i j := by
  funext z
  change C j (base 0 ((C i).symm z))=C j ((C i).symm z)
  rw [D.base_zero]

def fromQuotientCore (s : QuotientCore x d S hS hAb anchor D26 I C base D q) :
    CoverCore x d S hS hAb anchor I C base D q := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  refine NativeCompactCore.ofFamily s.val (NativeCompactCore.core_smooth s) ?_
    (D.projection ⁻¹' K) ((projection_proper I C base D).isCompact_preimage hK) ?_ s.property.2.2.2
  · constructor
    · intro i k z hz
      apply ContinuousMultilinearMap.ext
      intro v
      change s.val i z v=((R0 q).deck i k z (s.val i z)) v
      rw [nativeOrdered_deck_all_slots x d S hS hAb anchor A0 q i k z hz]
      rfl
    · intro ar z hz
      apply ContinuousMultilinearMap.ext
      intro v
      change s.val ar.2 (overlap I C ar.1 ar.2 z) v=
        ((R0 q).overlap ar z (s.val ar.1 z)) v
      rw [nativeOrdered_arrow_all_slots x d S hS hAb anchor A0 q ar z hz]
      have hz' : z∈(changeMap I C base 0 ar.1 ar.2).source := by
        rw [change_source,D.base_zero]
        exact hz
      have h := quotient_signed x d S hS hAb anchor D26 I C base D s 0 ar.1 ar.2 z hz'
        (fun a=>(overlapDerivative I C ar.1 ar.2 z).symm (v a))
      rw [zero_change I C base D,signedTransport_zero x d S hS hAb anchor D26] at h
      have hd := overlapDerivative_eq I C ar.1 ar.2 z hz
      rw [fderivWithin_of_isOpen (overlap I C ar.1 ar.2).open_source hz] at hd
      rw [←hd] at h
      change s.val ar.2 (overlap I C ar.1 ar.2 z) v=
        s.val ar.1 z (fun a=>(overlapDerivative I C ar.1 ar.2 z).symm (v a))
      simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h
  · intro i z hz hp
    exact hzero i z hz hp

def fromQuotient (s : QuotientCore x d S hS hAb anchor D26 I C base D q) :
    SignedCore x d S hS hAb anchor D26 I C base D (q:=q) :=
  ⟨fromQuotientCore x d S hS hAb anchor D26 I C base D s,
    quotient_signed x d S hS hAb anchor D26 I C base D s⟩

@[simp] theorem fromQuotient_read (s : QuotientCore x d S hS hAb anchor D26 I C base D q)
    (i : ι) (z : NativeE m) :
    (fromQuotient x d S hS hAb anchor D26 I C base D s).val.val i z=s.val i z := rfl

def equivalence : SignedCore x d S hS hAb anchor D26 I C base D (q:=q) ≃ₗ[ℝ]
    QuotientCore x d S hS hAb anchor D26 I C base D q where
  toFun := toQuotient x d S hS hAb anchor D26 I C base D
  invFun := fromQuotient x d S hS hAb anchor D26 I C base D
  left_inv s := by apply Subtype.ext; apply NativeCompactCore.ext; intro i z; rfl
  right_inv s := by apply NativeCompactCore.ext; intro i z; rfl
  map_add' s t := by apply NativeCompactCore.ext; intro i z; rfl
  map_smul' c s := by apply NativeCompactCore.ext; intro i z; rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationLocalCore
