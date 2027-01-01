import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointConnection
import KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothAdjointGerm
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart

/-!
Realization of smooth coefficients in the actual original end frame by
global smooth sections of the same original adjoint bundle. Smoothness of
the inverse colour coordinates is proved using a finite family of global
smooth test sections, not assumed as an additional frame condition.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointGerm
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour
open BoundaryEndSectionCoordinates BoundaryEndAdjointConnection BoundaryNativeEndFullChart

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

theorem exists_smooth_adjoint_value (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (q : ASDGeometry.Complement G) (v : Fiber E q) :
    ∃ T : Section E, SmoothSection E J T ∧ T q = v := by
  let ambientCharts := G.ambientCharts
  let ambientManifold := G.ambientManifold
  let fiberBundle := J.fiberBundle
  let vectorBundle := J.vectorBundle
  let smoothBundle := J.smoothBundle
  obtain ⟨V,hV,hl⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) AdjointModel (k := ∞) v
  obtain ⟨U,hUV,hU,hq⟩ := mem_nhds_iff.1 hV
  obtain ⟨T,hT,hg⟩ := BoundarySmoothAdjointGerm.exists_smooth_germ E J q
    (FiberBundle.extend AdjointModel v) U hU hq (hl.mono hUV)
  refine ⟨T,hT,?_⟩
  simpa using hg.self_of_nhds

def endInverse (G : Completion.Geometry d) (side : Bool)
    (q : ASDGeometry.Complement G) : UnitS3 × Completion.PositiveTime :=
  (openEndHomeomorph G side).symm q.val

def endInverseDomain (G : Completion.Geometry d) (side : Bool) :
    Set (ASDGeometry.Complement G) :=
  Subtype.val ⁻¹' (openEndHomeomorph G side).target

theorem endInverseDomain_open (G : Completion.Geometry d) (side : Bool) :
    IsOpen (endInverseDomain G side) :=
  (openEndHomeomorph G side).open_target.preimage continuous_subtype_val

theorem endInverse_smooth (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ (endInverse G side)
      (endInverseDomain G side) := by
  let ambientCharts := G.ambientCharts
  exact (openEndHomeomorph_symm_smooth G side).comp contMDiff_subtype_val.contMDiffOn
    (fun _ h => h)

theorem endPoint_mem_inverseDomain (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    ASDGeometry.endPoint G side p hp ∈ endInverseDomain G side :=
  (openEndHomeomorph G side).map_source (mem_univ p)

theorem endInverse_endPoint (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    endInverse G side (ASDGeometry.endPoint G side p hp) = p :=
  (openEndHomeomorph G side).left_inv (mem_univ p)

theorem endInverse_mem_endDomain (G : Completion.Geometry d) (side : Bool)
    (q : ASDGeometry.Complement G) (hq : q ∈ endInverseDomain G side) :
    endInverse G side q ∈ endDomain G side := by
  have he : ASDGeometry.openEndMap (d := d) side (endInverse G side q) = q.val :=
    (openEndHomeomorph G side).right_inv hq
  change ASDGeometry.openEndMap (d := d) side (endInverse G side q) ∉ range (Completion.surfaceMap d)
  rw [he]
  exact q.property

abbrev ColourIndex := Fin (Module.finrank ℝ HilbertSU2)

def colourBasis : Module.Basis ColourIndex ℝ HilbertSU2 := Module.finBasis ℝ HilbertSU2

def colourCoordinate (i : ColourIndex) : HilbertSU2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (colourBasis.coord i)

theorem colourCoordinate_sum (v : HilbertSU2) :
    ∑ i, colourCoordinate i v • colourBasis i = v := colourBasis.sum_repr v

/-- The actual end-colour values of finitely many genuine global sections,
assembled as a continuous linear map on the original Hilbert colour space. -/
def endColourMatrix (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ColourIndex → Section E) (p : UnitS3 × Completion.PositiveTime) :
    HilbertSU2 →L[ℝ] HilbertSU2 :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ HilbertSU2 HilbertSU2 (colourCoordinate i)
    (endAdjointCoefficient E side (T i) p)

theorem endColourMatrix_apply (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ColourIndex → Section E) (p : UnitS3 × Completion.PositiveTime) (v : HilbertSU2) :
    endColourMatrix E side T p v =
      ∑ i, colourCoordinate i v • endAdjointCoefficient E side (T i) p := by
  simp only [endColourMatrix, sum_apply]
  rfl

theorem endColourMatrix_identity (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ColourIndex → Section E) (p : UnitS3 × Completion.PositiveTime)
    (hT : ∀ i, endAdjointCoefficient E side (T i) p = colourBasis i) :
    endColourMatrix E side T p = ContinuousLinearMap.id ℝ HilbertSU2 := by
  ext v
  rw [endColourMatrix_apply]
  simp only [hT, ContinuousLinearMap.id_apply]
  exact colourCoordinate_sum v

theorem endColourMatrix_contMDiffAt (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (T : ColourIndex → Section E) (hT : ∀ i, SmoothSection E J (T i))
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,HilbertSU2 →L[ℝ] HilbertSU2) ∞
      (endColourMatrix E side T) p := by
  apply contMDiffAt_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ HilbertSU2 HilbertSU2 (colourCoordinate i)).contDiff).comp_contMDiffAt
    (endAdjointCoefficient_contMDiffAt E J side (T i) (hT i) p hp)

theorem endAdjointCoefficient_sum_smul (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ColourIndex → Section E) (a : ColourIndex → ASDGeometry.Complement G → ℝ)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    endAdjointCoefficient E side (fun q => ∑ i, a i q • T i q) p =
      ∑ i, a i (ASDGeometry.endPoint G side p hp) • endAdjointCoefficient E side (T i) p := by
  simp only [endAdjointCoefficient, dite_eq_left hp, map_sum, map_smul]

/-- Every smooth colour coefficient on an open part of the actual end has
the germ of a global smooth section of the original adjoint bundle. -/
theorem exists_smooth_end_germ (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (p₀ : UnitS3 × Completion.PositiveTime) (hp₀ : p₀ ∈ endDomain G side)
    (f : UnitS3 × Completion.PositiveTime → HilbertSU2)
    (V : Set (UnitS3 × Completion.PositiveTime)) (hV : IsOpen V) (hpV : p₀ ∈ V)
    (hf : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,HilbertSU2) ∞ f V) :
    ∃ T : Section E, SmoothSection E J T ∧ endAdjointCoefficient E side T =ᶠ[𝓝 p₀] f := by
  let ambientCharts := G.ambientCharts
  let ambientManifold := G.ambientManifold
  let fiberBundle := J.fiberBundle
  let vectorBundle := J.vectorBundle
  let smoothBundle := J.smoothBundle
  classical
  let q₀ := ASDGeometry.endPoint G side p₀ hp₀
  let q₃ := ASDGeometry.endBoundaryPoint G side p₀ hp₀
  have hex (i : ColourIndex) : ∃ T : Section E, SmoothSection E J T ∧
      T q₀ = (endColour E side p₀.2 q₃).symm (colourBasis i) :=
    exists_smooth_adjoint_value E J q₀ ((endColour E side p₀.2 q₃).symm (colourBasis i))
  choose Ts hTs hvalue using hex
  let A := endColourMatrix E side Ts
  have hA (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
      ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,HilbertSU2 →L[ℝ] HilbertSU2) ∞ A p :=
    endColourMatrix_contMDiffAt E J side Ts hTs p hp
  have hA₀ : A p₀ = ContinuousLinearMap.id ℝ HilbertSU2 := by
    apply endColourMatrix_identity E side Ts p₀
    intro i
    simp only [endAdjointCoefficient, dite_eq_left hp₀]
    change endColour E side p₀.2 q₃ (Ts i q₀) = colourBasis i
    rw [hvalue i, LinearIsometryEquiv.apply_symm_apply]
  have hAinv₀ : (A p₀).IsInvertible := by
    rw [hA₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ HilbertSU2,rfl⟩
  have hAc : ContinuousOn A (endDomain G side) :=
    fun p hp => (hA p hp).continuousAt.continuousWithinAt
  let R := V ∩ (endDomain G side ∩ {p | (A p).IsInvertible})
  have hR : IsOpen R := hV.inter (hAc.isOpen_inter_preimage (endDomain_open G side)
    ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  have hpR : p₀ ∈ R := ⟨hpV,hp₀,hAinv₀⟩
  let W := endInverseDomain G side ∩ endInverse G side ⁻¹' R
  have hW : IsOpen W := (endInverse_smooth G side).continuousOn.isOpen_inter_preimage
    (endInverseDomain_open G side) hR
  have hqW : q₀ ∈ W := by
    refine ⟨endPoint_mem_inverseDomain G side p₀ hp₀,?_⟩
    change endInverse G side (ASDGeometry.endPoint G side p₀ hp₀) ∈ R
    rw [endInverse_endPoint]
    exact hpR
  let α : ColourIndex → ASDGeometry.Complement G → ℝ :=
    fun i q => colourCoordinate i ((A (endInverse G side q)).inverse (f (endInverse G side q)))
  let l : Section E := fun q => ∑ i, α i q • Ts i q
  have hl : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun q => (⟨q,l q⟩ : TotalSpace AdjointModel (Fiber E))) W := by
    intro q hq
    have he := (endInverse_smooth G side).contMDiffAt
      ((endInverseDomain_open G side).mem_nhds hq.1)
    have hai := (hq.2.2.2.contDiffAt_map_inverse).comp_contMDiffAt
      (hA (endInverse G side q) hq.2.2.1)
    have hc := (hai.clm_apply (hf.contMDiffAt (hV.mem_nhds hq.2.1))).comp q he
    apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.sum_section
    intro i _
    exact ((colourCoordinate i).contDiff.comp_contMDiffAt hc).smul_section (hTs i q)
  obtain ⟨T,hT,hgerm⟩ := BoundarySmoothAdjointGerm.exists_smooth_germ E J q₀ l W hW hqW hl
  have hlcoeff (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ R) :
      endAdjointCoefficient E side l p = f p := by
    rw [endAdjointCoefficient_sum_smul E side Ts α p hp.2.1]
    simp only [α, endInverse_endPoint]
    rw [← endColourMatrix_apply E side Ts p]
    exact (hp.2.2.inverse_apply_eq.mp rfl).symm
  refine ⟨T,hT,?_⟩
  have hc := (endPointLocal_contMDiffAt G side q₀ p₀ hp₀).continuousAt
  have hg : ∀ᶠ p in 𝓝 p₀,
      T (endPointLocal G side q₀ p) = l (endPointLocal G side q₀ p) := by
    have hqg : ∀ᶠ q in 𝓝 (endPointLocal G side q₀ p₀), T q = l q := by
      rw [endPointLocal_eq G side q₀ p₀ hp₀]
      exact hgerm
    exact hc hqg
  filter_upwards [hR.mem_nhds hpR,hg] with p hp hgp
  rw [endPointLocal_eq G side q₀ p hp.2.1] at hgp
  have hcoeff : endAdjointCoefficient E side T p = endAdjointCoefficient E side l p := by
    simp only [endAdjointCoefficient, dite_eq_left hp.2.1, hgp]
  exact hcoeff.trans (hlcoeff p hp)

/-- Actual boundary point of an end coordinate, totalized away from the
open complement end only. -/
def endBoundaryLocal (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) : Complement (ASDGeometry.endKnot (K := K) side) := by
  classical
  exact if hp : p ∈ endDomain G side then ASDGeometry.endBoundaryPoint G side p hp
    else chosenPoint (ASDGeometry.endKnot (K := K) side)

theorem endBoundaryLocal_eq (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    endBoundaryLocal G side p = ASDGeometry.endBoundaryPoint G side p hp := by
  exact dite_eq_left hp

theorem endBoundaryLocal_smooth (G : Completion.Geometry d) (side : Bool) :
    ContMDiffOn Completion.ambientEndModel (𝓡 3) ∞ (endBoundaryLocal G side) (endDomain G side) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff (I := Completion.ambientEndModel) (I' := (𝓡 3))
    (complementOpen (ASDGeometry.endKnot (K := K) side)) (endBoundaryLocal G side) p).mp
  apply contMDiffAt_fst.congr_of_eventuallyEq
  filter_upwards [(endDomain_open G side).mem_nhds hp] with r hr
  change (endBoundaryLocal G side r).val = r.1
  rw [endBoundaryLocal_eq G side r hr]
  rfl

/-- Arbitrary original smooth boundary scalar is the germ of a global
smooth actual adjoint section in the original end frame. -/
theorem exists_smooth_boundary_germ (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f) :
    ∃ T : Section E, SmoothSection E J T ∧ boundaryAdjointSection E side t T =ᶠ[𝓝 q] f := by
  let F := f ∘ endBoundaryLocal G side
  have hF := hf.comp_contMDiffOn (endBoundaryLocal_smooth G side)
  have hp : endPosition side t q ∈ endDomain G side := endPosition_not_surface G side t q
  obtain ⟨T,hT,hg⟩ := exists_smooth_end_germ E J side (endPosition side t q) hp F
    (endDomain G side) (endDomain_open G side) hp hF
  refine ⟨T,hT,?_⟩
  have h := hg.comp_tendsto (BoundaryEndSliceDerivative.endPosition_contMDiff side t q).continuousAt
  filter_upwards [h] with r hr
  change endAdjointCoefficient E side T (endPosition side t r) =
    f (endBoundaryLocal G side (endPosition side t r)) at hr
  rw [endAdjointCoefficient_endPosition, endBoundaryLocal_eq G side (endPosition side t r)
    (endPosition_not_surface G side t r)] at hr
  exact hr

#print axioms exists_smooth_adjoint_value
#print axioms endColourMatrix_contMDiffAt
#print axioms exists_smooth_end_germ
#print axioms exists_smooth_boundary_germ

end KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointGerm
