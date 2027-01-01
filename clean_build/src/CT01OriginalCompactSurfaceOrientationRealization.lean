import GP031055ActualRayDescent
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055



local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

section
variable {X ι : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I4 ∞ X]
    [Fintype ι] (p : SmoothPartitionOfUnity ι I4 X univ) (A : ι → X → TopForm)

def partitionTopForm (q : X) : TopForm := ∑ i, p i q • A i q

omit [IsManifold I4 ∞ X] in
theorem partitionTopForm_apply (q : X) (v : Fin 2 → V) :
    partitionTopForm p A q v = ∑ i, p i q * A i q v := by
  classical
  simp [partitionTopForm,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

omit [IsManifold I4 ∞ X] in
theorem partitionTopForm_positive (R : X → (Fin 2 → V) → Prop)
    (hA : ∀ (i : ι) (q : X), p i q ≠ 0 → ∀ v, 0 < A i q v ↔ R q v)
    (q : X) (v : Fin 2 → V) : 0 < partitionTopForm p A q v ↔ R q v := by
  classical
  rw [partitionTopForm_apply]
  have hw : ∃ i, 0 < p i q := by
    by_contra! hn
    have hz : ∀ i, p i q = 0 := fun i => le_antisymm (hn i) (p.nonneg i q)
    have hs := p.sum_eq_one (mem_univ q)
    simp only [hz] at hs
    norm_num at hs
  constructor
  · contrapose!
    intro h
    apply Finset.sum_nonpos
    intro i hi
    by_cases hpi : p i q = 0
    · simp [hpi]
    · exact mul_nonpos_of_nonneg_of_nonpos (p.nonneg i q)
        (le_of_not_gt (fun hp => h ((hA i q hpi v).mp hp)))
  · intro h
    obtain ⟨i,hi⟩ := hw
    apply Finset.sum_pos'
    · intro j hj
      by_cases hp : p j q = 0
      · simp [hp]
      · exact mul_nonneg (p.nonneg j q) ((hA j q hp v).mpr h).le
    · exact ⟨i,Finset.mem_univ _,mul_pos hi ((hA i q hi.ne' v).mpr h)⟩

/-- A partition-of-unity realization of a compatible oriented atlas ray
by a genuine smoothly varying, everywhere nonvanishing top form. -/
def smoothOrientationByPartition
    (R : X → (Fin 2 → V) → Prop)
    (hA : ∀ (i : ι) (q : X), p i q ≠ 0 → ∀ v, 0 < A i q v ↔ R q v)
    (hR : ∀ q, ∃ v, R q v)
    (hs : ∀ (i : ι) (a : X), let e := extChartAt I4 a
        ContDiffOn ℝ ∞ (fun z => p i (e.symm z) * A i (e.symm z) (chartFrame a z)) e.target) :
    SmoothOrientation (n := 2) X where
  topForm := partitionTopForm p A
  nonvanishing q := by
    obtain ⟨v,hv⟩ := hR q
    intro he
    have hp := (partitionTopForm_positive p A R hA q v).mpr hv
    rw [he] at hp
    exact (lt_irrefl 0) hp
  coefficients_smooth a := by
    let e := extChartAt I4 a
    change ContDiffOn ℝ ∞ (fun z => partitionTopForm p A (e.symm z) (chartFrame a z)) e.target
    have hq : ContDiffOn ℝ ∞ (fun z => ∑ i, p i (e.symm z) * A i (e.symm z) (chartFrame a z)) e.target :=
      by apply ContDiffOn.sum; intro i hi; exact hs i a
    exact hq.congr (fun z _ => partitionTopForm_apply p A (e.symm z) (chartFrame a z))
end

#print axioms smoothOrientationByPartition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055



local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

section
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace V X] [ChartedSpace V M] [IsManifold I4 ∞ X] [IsManifold I4 ∞ M] [T2Space M]
    (O : SmoothOrientation (n := 2) M) (f : X → M)
    
def localOrientationForm (q : X) : TopForm :=
  (O.topForm (f q)).compContinuousLinearMap (mfderiv I4 I4 f q)

theorem localOrientationForm_chartSmooth (U : Set X) (hU : IsOpen U)
    (hf : ContMDiffOn I4 I4 ∞ f U) (a : X) :
    let e := extChartAt I4 a
    ContDiffOn ℝ ∞ (fun z => localOrientationForm O f (e.symm z) (chartFrame a z))
      (e.target ∩ e.symm ⁻¹' U) := by
  let e := extChartAt I4 a
  let W := e.target ∩ e.symm ⁻¹' U
  let F : V → M := f ∘ e.symm
  have hd : ContMDiffOn I4 I4 ∞ e.symm e.target := contMDiffOn_extChartAt_symm a
  have hW : IsOpen W := hd.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target a) hU
  have hF : ContMDiffOn I4 I4 ∞ F W := hf.comp (hd.mono inter_subset_left) inter_subset_right
  change ContDiffOn ℝ ∞ _ W
  apply (nativeOrientationParameterCoefficient_contDiffOn O F W hW hF).congr
  intro z hz
  have hdif := (hd.contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hfdif := (hf.contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hfdif hdif
  change (O.topForm (f (e.symm z))) (fun i => mfderiv I4 I4 f (e.symm z) (chartFrame a z i)) = _
  simp only [nativeOrientationParameterCoefficient,nativeOrientationParameterTangent,F,chartFrame,
    hcomp,ContinuousLinearMap.comp_apply]
  rfl

theorem weightedLocalOrientation_chartSmooth (U : Set X) (hU : IsOpen U)
    (hf : ContMDiffOn I4 I4 ∞ f U) (ψ : X → ℝ) (hψ : ContMDiff I4 𝓘(ℝ,ℝ) ∞ ψ)
    (hs : tsupport ψ ⊆ U) (a : X) :
    let e := extChartAt I4 a
    ContDiffOn ℝ ∞ (fun z => (ψ (e.symm z)) * localOrientationForm O f (e.symm z) (chartFrame a z))
      e.target := by
  let e := extChartAt I4 a
  let W := e.target ∩ e.symm ⁻¹' U
  let F : V → ℝ := fun z => ψ (e.symm z)
  let H : V → ℝ := fun z => localOrientationForm O f (e.symm z) (chartFrame a z)
  have hd : ContMDiffOn I4 I4 ∞ e.symm e.target := contMDiffOn_extChartAt_symm a
  have hEt : IsOpen e.target := isOpen_extChartAt_target a
  have hW : IsOpen W := hd.continuousOn.isOpen_inter_preimage hEt hU
  have hF : ContDiffOn ℝ ∞ F e.target := contMDiffOn_iff_contDiffOn.mp (hψ.comp_contMDiffOn hd)
  have hH : ContDiffOn ℝ ∞ H W := localOrientationForm_chartSmooth O f U hU hf a
  change ContDiffOn ℝ ∞ (fun z => F z * H z) e.target
  intro z hz
  by_cases h : e.symm z ∈ U
  · exact ((hF.contDiffAt (hEt.mem_nhds hz)).mul (hH.contDiffAt (hW.mem_nhds ⟨hz,h⟩))).contDiffWithinAt
  · have ht : e.symm z ∉ tsupport ψ := fun hp => h (hs hp)
    have he : e.target ∩ e.symm ⁻¹' (tsupport ψ)ᶜ ∈ 𝓝 z :=
      (hd.continuousOn.isOpen_inter_preimage hEt (show IsClosed (tsupport ψ) from isClosed_closure).isOpen_compl).mem_nhds ⟨hz,ht⟩
    have heq : (fun z => F z * H z) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with z' hz'
      have h' : e.symm z' ∉ tsupport ψ := hz'.2
      have hz0 : ψ (e.symm z') = 0 := image_eq_zero_of_notMem_tsupport h'
      change ψ (e.symm z') * H z' = 0
      rw [hz0,zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

end

#print axioms weightedLocalOrientation_chartSmooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055



local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I4 ∞ X]
structure RealizedPatch (X : Type*) [TopologicalSpace X] [ChartedSpace V X]
    (R : X → (Fin 2 → V) → Prop) where
  U : TopologicalSpace.Opens X
  form : X→TopForm
  ray : ∀q∈U,∀w,0<form q w ↔ R q w
  weighted : ∀ (ψ : X→ℝ),ContMDiff I4 𝓘(ℝ,ℝ) ∞ ψ → tsupport ψ ⊆ U →
    ∀a : X, let e := extChartAt I4 a
      ContDiffOn ℝ ∞ (fun z=>ψ (e.symm z)*form (e.symm z) (chartFrame a z)) e.target
def realizedByMap {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I4 ∞ M] [T2Space M]
    {R : X→(Fin 2→V)→Prop} (U : TopologicalSpace.Opens X) (O : SmoothOrientation (n:=2) M)
    (f : X→M) (hf : ContMDiffOn I4 I4 ∞ f U)
    (h : ∀q∈U,∀ w,0<localOrientationForm O f q w ↔ R q w) : RealizedPatch X R :=
  ⟨U,localOrientationForm O f,h,weightedLocalOrientation_chartSmooth O f U U.isOpen hf⟩

theorem compactRealization [T2Space X] [SigmaCompactSpace X] [CompactSpace X]
    (R : X→(Fin 2→V)→Prop) (pos : ∀q,∃w,R q w)
    (patches : ∀q : X,∃ C : RealizedPatch X R,q∈C.U) :
    ∃O : SmoothOrientation (n:=2) X, ∀q w,0<O.topForm q w ↔ R q w := by
  classical
  choose C hC using patches
  have cover : (univ : Set X) ⊆ ⋃q : X,((C q).U : Set X) := fun q _=>mem_iUnion.mpr ⟨q,hC q⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun i=>(C i).U.isOpen) cover
  have finitecover : (univ : Set X) ⊆ ⋃i : t,((C i.val).U : Set X) := by
    intro a ha; obtain ⟨q,hq⟩ := mem_iUnion.mp (ht ha); obtain ⟨hq,h⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,h⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I4 isClosed_univ
    (fun i : t=>((C i.val).U : Set X)) (fun i=>(C i.val).U.isOpen) finitecover
  have hA (i : t) (q : X) (hi : w i q ≠ 0) := (C i.val).ray q (hw i (subset_tsupport _ hi))
  let O := smoothOrientationByPartition w (fun i=>(C i.val).form) R hA pos (fun i=>(C i.val).weighted (w i) (w i).contMDiff (hw i))
  exact ⟨O,partitionTopForm_positive w (fun i=>(C i.val).form) R hA⟩

#print axioms compactRealization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055



local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
variable {X N M H : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [TopologicalSpace H] (J : ModelWithCorners ℝ V H) [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace V M]
    {f : N→X} (hf : IsOpenEmbedding f) (D : Diffeomorph J I4 N (pieceImage hf) ∞)
    (hD : ∀p,(D p).val=f p) (p₀ : N) (U : TopologicalSpace.Opens N) (g : N→M)
    (gs : ContMDiffOn J I4 ∞ g U)
local notation "Y" => pieceImage hf
def pulledPatchDomain : TopologicalSpace.Opens X := ⟨f '' U,hf.isOpenMap _ U.isOpen⟩
def inverseParameter (q : X) : M := by
  classical
  exact dite (q∈Y) (fun h=>g (D.symm ⟨q,h⟩)) (fun _=>g p₀)
omit [TopologicalSpace M] [ChartedSpace V M] in
private theorem inverseParameter_eq (q : Y) : inverseParameter J hf D p₀ g q.val=g (D.symm q) := by
  simp [inverseParameter,q.property]
include hD in
omit [TopologicalSpace M] [ChartedSpace V M] in
theorem inverseParameter_after (p : N) : inverseParameter J hf D p₀ g (f p)=g p := by
  rw [←hD p,inverseParameter_eq,Diffeomorph.symm_apply_apply]
include hD gs in
theorem inverseParameter_smoothOn :
    ContMDiffOn I4 I4 ∞ (inverseParameter J hf D p₀ g) (pulledPatchDomain hf U) := by
  rintro _ ⟨p,hp,rfl⟩
  have hs : ContMDiffAt J I4 ∞ g (D.symm (D p)) := by rw [Diffeomorph.symm_apply_apply]; exact gs.contMDiffAt (U.isOpen.mem_nhds hp)
  have h := hs.comp (D p) (D.symm.contMDiff (D p))
  have hh : (fun q : Y => inverseParameter J hf D p₀ g q.val)=g ∘ D.symm :=
    funext (inverseParameter_eq J hf D p₀ g)
  rw [←hh] at h
  rw [←hD p]
  exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt

include hD gs in
theorem inverseParameter_chain (p : N) (hp : p∈U) (v : V) :
    mfderiv I4 I4 (inverseParameter J hf D p₀ g) (f p) (mfderiv J I4 f p v)=mfderiv J I4 g p v := by
  let F := inverseParameter J hf D p₀ g
  let W := pulledPatchDomain hf U
  have mem : f p∈W := ⟨p,hp,rfl⟩
  have sf : ContMDiff J I4 ∞ f := by
    have eq : f = Subtype.val ∘ D := funext (fun z=>(hD z).symm)
    rw [eq]; exact contMDiff_subtype_val.comp D.contMDiff
  have hF : ContMDiffAt I4 I4 ∞ F (f p) :=
    (inverseParameter_smoothOn J hf D hD p₀ U g gs).contMDiffAt (W.isOpen.mem_nhds mem)
  have eq : F ∘ f=g := funext (inverseParameter_after J hf D hD p₀ g)
  have diff := mfderiv_comp p (hF.mdifferentiableAt (by simp)) ((sf p).mdifferentiableAt (by simp))
  rw [eq] at diff
  exact congrArg (fun L : V→L[ℝ]V=>L v) diff.symm

#print axioms inverseParameter_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055



local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
variable {X N M H : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I4 ∞ X]
    [TopologicalSpace H] (J : ModelWithCorners ℝ V H) [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold I4 ∞ M] [T2Space M]
    {f : N→X} (hf : IsOpenEmbedding f) (D : Diffeomorph J I4 N (pieceImage hf) ∞)
    (hD : ∀p,(D p).val=f p) (p₀ : N) (U : TopologicalSpace.Opens N) (g : N→M)
    (gs : ContMDiffOn J I4 ∞ g U)
local notation "Y" => pieceImage hf
include hD gs in
theorem patchFromActualBranch (hp₀ : p₀∈U) (O : SmoothOrientation (n:=2) M) {R : X→(Fin 2→V)→Prop}
    (sur : ∀p∈U,Surjective (mfderiv J I4 f p))
    (ray : ∀p∈U,∀w,R (f p) w ↔ ∃v : Fin 2→V,
      (∀i,mfderiv J I4 f p (v i)=w i) ∧ 0<O.topForm (g p) (fun i=>mfderiv J I4 g p (v i))) :
    ∃ C : RealizedPatch X R,f p₀∈C.U := by
  let F := inverseParameter J hf D p₀ g
  let W := pulledPatchDomain hf U
  have agree : ∀q∈W,∀w,0<localOrientationForm O F q w ↔ R q w := by
    rintro _ ⟨p,hp,rfl⟩ w
    rw [ray p hp]
    change 0 < O.topForm (F (f p)) (fun i=>mfderiv I4 I4 F (f p) (w i)) ↔ _
    have ep : F (f p)=g p := inverseParameter_after J hf D hD p₀ g p
    rw [ep]
    constructor
    · intro h
      choose v hv using fun i=>sur p hp (w i)
      refine ⟨v,hv,?_⟩
      have ev : (fun i=>mfderiv I4 I4 F (f p) (w i))=(fun i=>mfderiv J I4 g p (v i)) := by
        funext i; rw [←hv i]; exact inverseParameter_chain J hf D hD p₀ U g gs p hp _
      exact lt_of_lt_of_eq h (congrArg (fun z : Fin 2→V=>O.topForm (g p) z) ev)
    · rintro ⟨v,hv,h⟩
      have ev : (fun i=>mfderiv I4 I4 F (f p) (w i))=(fun i=>mfderiv J I4 g p (v i)) := by
        funext i; rw [←hv i]; exact inverseParameter_chain J hf D hD p₀ U g gs p hp _
      exact lt_of_lt_of_eq h (congrArg (fun z : Fin 2→V=>O.topForm (g p) z) ev.symm)
  exact ⟨realizedByMap W O F (inverseParameter_smoothOn J hf D hD p₀ U g gs) agree,⟨p₀,hp₀,rfl⟩⟩

#print axioms patchFromActualBranch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
