import Lean
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialTransportGivesItsSameGlobalSU2Frame
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
open Set Filter Function Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 500000
open private restrictedFrame complementFrameDomain complementFrameDomain_open
  complementFrameDomain_cover from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private actualNormTransition_pointwise_smooth normalizedTransition_mulVec_value
  coordinateBasis₂ from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private exists_compact_plateau_in_open from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G)
local notation "Body" => ASDGeometry.Complement G

/-- All actual smooth nested plateaux, not a chosen frame over a loop. -/
structure NativePatch where
  center : Body
  outer : Body → ℝ
  inner : Body → ℝ
  smoothOuter :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ outer
  smoothInner :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ inner
  supportOuter : tsupport outer ⊆ complementFrameDomain E center
  supportInner : tsupport inner ⊆ complementFrameDomain E center ∩ interior {q | outer q = 1}

def active (i : NativePatch E) : Set Body :=
  (complementFrameDomain E i.center ∩ interior {q | i.outer q = 1}) ∩
    interior {q | i.inner q = 1}

def activeTime (Q : ℝ → Body) (i : NativePatch E) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ Q t ∈ active E i}

def coeff (A : ASDConfiguration.SmoothSU2Connection E) (Q : ℝ → Body)
    (i : NativePatch E) : ℝ → Matrix2 := by
  letI := G.ambientCharts
  exact curveCoefficient (𝓡 4) (plateauMatrix E i.center i.outer i.inner A) Q

/-- The direction of the change is source i to target j. -/
def changeFrame (Q : ℝ → Body) (i j : NativePatch E) (t : ℝ) : Matrix2 :=
  actualNormTransition E i.center j.center (Q t)

private theorem cover (q : Body) : ∃ i : NativePatch E, q ∈ active E i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨a,ha⟩ := mem_iUnion.mp (complementFrameDomain_cover E (mem_univ q))
  have hsub : {q} ⊆ complementFrameDomain E a := singleton_subset_iff.mpr ha
  obtain ⟨H,χ,_,hHU,_,hχ,hχH,hχOne⟩ :=
    exists_compact_plateau_in_open G {q} (complementFrameDomain E a) isCompact_singleton
      (complementFrameDomain_open E a) hsub
  let V := complementFrameDomain E a ∩ interior {y | χ y = 1}
  have hV : IsOpen V := (complementFrameDomain_open E a).inter isOpen_interior
  have hq : q ∈ V := ⟨ha,mem_interior_iff_mem_nhds.mpr (hχOne q rfl)⟩
  obtain ⟨L,ψ,_,hLV,_,hψ,hψL,hψOne⟩ :=
    exists_compact_plateau_in_open G {q} V isCompact_singleton hV (singleton_subset_iff.mpr hq)
  exact ⟨⟨a,χ,ψ,hχ,hψ,hχH.trans hHU,hψL.trans hLV⟩,
    hq,mem_interior_iff_mem_nhds.mpr (hψOne q rfl)⟩

private theorem actualColumnRead (i : NativePatch E) :
    ∀ l, ASDConfiguration.SmoothSection E (cutColumn E i.center i.outer l) :=
  original_normalized_cut_column_smooth E i.center i.outer i.smoothOuter i.supportOuter

private theorem identityTransition (a q : Body) : actualNormTransition E a a q = 1 := by
  ext i j
  change (restrictedFrame E a q ((restrictedFrame E a q).symm (coordinateBasis₂ j))) i =
    (1 : Matrix2) i j
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply,Matrix.one_apply,eq_comm]

private theorem composeTransition (a b c q : Body) :
    actualNormTransition E b c q * actualNormTransition E a b q =
      actualNormTransition E a c q := by
  ext i j
  rw [Matrix.mul_apply]
  let x := restrictedFrame E b q ((restrictedFrame E a q).symm (coordinateBasis₂ j))
  change ∑ k : Fin 2, actualNormTransition E b c q i k * x k =
    (restrictedFrame E c q ((restrictedFrame E a q).symm (coordinateBasis₂ j))) i
  rw [← normalizedTransition_mulVec_value E b c q x i]
  simp only [x,LinearIsometryEquiv.symm_apply_apply]

def ExpectedOriginalCrossFrameEquationB3054 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (A : ASDConfiguration.SmoothSU2Connection E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Q : ℝ → ASDGeometry.Complement G), ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q →
    (∀ q, ∃ i : NativePatch E, q ∈ active E i) ∧
    (∀ i, IsOpen (active E i) ∧ ContDiff ℝ ∞ (coeff E A Q i) ∧
      ∀ t, coeff E A Q i t ∈ su2) ∧
    (∀ i j, ContDiffOn ℝ ∞ (changeFrame E Q i j)
      ((Q ⁻¹' active E i) ∩ (Q ⁻¹' active E j))) ∧
    (∀ i j t, Q t ∈ active E i → Q t ∈ active E j →
      HasDerivAt (changeFrame E Q i j)
        (changeFrame E Q i j t * coeff E A Q i t -
          coeff E A Q j t * changeFrame E Q i j t) t) ∧
    (∀ i t, changeFrame E Q i i t = 1) ∧
    (∀ i j k t, changeFrame E Q j k t * changeFrame E Q i j t = changeFrame E Q i k t)

theorem the_original_smooth_path_has_its_actual_normalized_transition_equation :
    ExpectedOriginalCrossFrameEquationB3054.{u} := by
  intro K disk G E A
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Q hQ
  refine ⟨cover E, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hlie,hform,_⟩ :=
      the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
        E i.center i.outer i.inner A (actualColumnRead E i) i.smoothInner i.supportInner
    exact ⟨((complementFrameDomain_open E i.center).inter isOpen_interior).inter isOpen_interior,
      curveCoefficient_contDiff (𝓡 4) (plateauMatrix E i.center i.outer i.inner A) hform Q hQ,
      fun _ => hlie _ _⟩
  · intro i j
    have h : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Matrix2) ∞ (changeFrame E Q i j)
        ((Q ⁻¹' active E i) ∩ (Q ⁻¹' active E j)) :=
      (actualNormTransition_pointwise_smooth E i.center j.center).comp hQ.contMDiffOn
        (fun _ hx => ⟨hx.1.1.1,hx.2.1.1⟩)
    exact h.contDiffOn
  · intro i j t hi hj
    have hw : Q t ∈ complementFrameDomain E i.center ∩ complementFrameDomain E j.center :=
      ⟨hi.1.1,hj.1.1⟩
    have hs := ((actualNormTransition_pointwise_smooth E i.center j.center) (Q t) hw).contMDiffAt
      (((complementFrameDomain_open E i.center).inter
        (complementFrameDomain_open E j.center)).mem_nhds hw)
    have hd := matrixAlongCurve_hasDerivAt (𝓡 4) (actualNormTransition E i.center j.center) Q
      (hs.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))
    let v := realCurveTangent (𝓡 4) Q t
    have hprod := the_same_native_connection_has_the_actual_normalized_overlap_product_rule
      E A i.center j.center i.outer j.outer (actualColumnRead E i) (actualColumnRead E j)
      (Q t) hw (mem_interior_iff_mem_nhds.mp hi.1.2)
        (mem_interior_iff_mem_nhds.mp hj.1.2) v
    have hi1 := interior_subset hi.2
    change i.inner (Q t) = 1 at hi1
    have hj1 := interior_subset hj.2
    change j.inner (Q t) = 1 at hj1
    apply hd.congr_deriv
    simp only [changeFrame,coeff,curveCoefficient,plateauMatrix,ContinuousLinearMap.smul_apply,
      hi1,hj1,one_smul]
    exact (sub_eq_of_eq_add' hprod).symm
  · exact fun i t => identityTransition E i.center (Q t)
  · exact fun i j k t => composeTransition E i.center j.center k.center (Q t)

/-- Preserve SU₂ on the precise patches; outside them only the harmless
totalization is used. No transport value outside an active time is asserted. -/
private def asGroup (B : Matrix2) : SU2 := by
  classical
  exact if h : B ∈ SU2 then ⟨B,h⟩ else 1

private theorem asGroup_value (B : Matrix2) (h : B ∈ SU2) :
    (asGroup B : Matrix2) = B := by
  simp only [asGroup,dif_pos h]

private def lineForm : Matrix2 →L[ℝ] ℝ →L[ℝ] Matrix2 :=
  ContinuousLinearMap.smulRightL ℝ ℝ Matrix2 (ContinuousLinearMap.id ℝ ℝ)

private theorem lineForm_apply (X : Matrix2) (v : ℝ) : lineForm X v = v • X := rfl

private theorem lineForm_one (X : Matrix2) : lineForm X 1 = X := by
  rw [lineForm_apply,one_smul]

attribute [local instance] LieRing.ofAssociativeRing

def ExpectedOriginalAtlasTransportB3054 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (A : ASDConfiguration.SmoothSU2Connection E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Q : ℝ → ASDGeometry.Complement G), ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q →
    (∀ t, ∃ i : NativePatch E, Q t ∈ active E i) ∧
    ∀ a : NativePatch E, Q 0 ∈ active E a →
      ∃ P : NativePatch E → ℝ → SU2,
        P a 0 = 1 ∧
        (∀ i t, t ∈ activeTime E Q i →
          HasDerivWithinAt (fun s => (P i s : Matrix2))
            (-(coeff E A Q i t * (P i t : Matrix2))) (activeTime E Q i) t) ∧
        (∀ i j t, t ∈ activeTime E Q i → t ∈ activeTime E Q j →
          P j t = actualNormTransitionGroup E i.center j.center (Q t) * P i t) ∧
        ∀ V : NativePatch E → ℝ → Matrix2, V a 0 = 1 →
          (∀ i t, t ∈ activeTime E Q i → V i t ∈ SU2 ∧
            HasDerivWithinAt (V i) (-(coeff E A Q i t * V i t)) (activeTime E Q i) t) →
          (∀ i j t, t ∈ activeTime E Q i → t ∈ activeTime E Q j →
            V j t = changeFrame E Q i j t * V i t) →
          ∀ i t, t ∈ activeTime E Q i → V i t = (P i t : Matrix2)

theorem the_same_unrestricted_path_has_its_unique_actual_atlas_transport :
    ExpectedOriginalAtlasTransportB3054.{u} := by
  intro K disk G E A
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Q hQ
  obtain ⟨covering,hcoeff,hΓ,hd,hId,hMul⟩ :=
    the_original_smooth_path_has_its_actual_normalized_transition_equation E A Q hQ
  refine ⟨fun t => covering (Q t), ?_⟩
  intro a ha
  let U (i : NativePatch E) := Q ⁻¹' active E i
  let B (i : NativePatch E) (t : ℝ) := lineForm (coeff E A Q i t)
  let H (i j : NativePatch E) (t : ℝ) := changeFrame E Q j i t
  have ho (i : NativePatch E) : IsOpen (U i) :=
    (hcoeff i).1.preimage hQ.continuous
  have hs (i : NativePatch E) : ContDiffOn ℝ ∞ (B i) (U i) :=
    (lineForm.contDiff.comp (hcoeff i).2.1).contDiffOn
  have hg (i j : NativePatch E) : ContDiffOn ℝ ∞ (H i j) (U i ∩ U j) :=
    (hΓ j i).mono (fun _ h => ⟨h.2,h.1⟩)
  have hrow (i j : NativePatch E) (t : ℝ) (hi : t ∈ U i) (hj : t ∈ U j) (v : ℝ) :
      fderiv ℝ (H i j) t v = H i j t * B j t v - B i t v * H i j t := by
    have e : HasDerivAt (H i j) (H i j t * coeff E A Q j t - coeff E A Q i t * H i j t) t :=
      hd j i t hj hi
    rw [e.hasFDerivAt.fderiv]
    change v • (H i j t * coeff E A Q j t - coeff E A Q i t * H i j t) =
      H i j t * (v • coeff E A Q j t) - (v • coeff E A Q i t) * H i j t
    rw [smul_sub,mul_smul_comm,smul_mul_assoc]
  have hunit (i j : NativePatch E) (t : ℝ) : H i j t ∈ SU2 :=
    (actualNormTransitionGroup E j.center i.center (Q t)).property
  obtain ⟨P,hP,hUnique,_⟩ :=
    OriginalAtlasRadialTransportGivesItsSameGlobalSU2Frame.the_actual_atlas_radial_transport_gives_its_same_global_su2_frame
      ℝ (NativePatch E) U B H a ho (fun t => covering (Q t)) ha hs
      (fun i t _ v => su2.smul_mem v ((hcoeff i).2.2 t)) hg
      (fun i j t _ _ => hunit i j t) (fun i t _ => hId i t)
      (fun i j k t _ _ _ => hMul k j i t) hrow
  let W (i : NativePatch E) := P i 1
  have eD (i : NativePatch E) :
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ t • (1 : ℝ) ∈ U i} = activeTime E Q i := by
    ext t
    simp only [U,activeTime,Set.mem_setOf_eq,smul_eq_mul,mul_one,Set.mem_preimage]
  have eB (i : NativePatch E) (t : ℝ) : B i (t • (1 : ℝ)) 1 = coeff E A Q i t := by
    simp only [B,smul_eq_mul,mul_one,lineForm_one]
  have eH (i j : NativePatch E) (t : ℝ) : H i j (t • (1 : ℝ)) = changeFrame E Q j i t := by
    simp only [H,smul_eq_mul,mul_one]
  have h0 : W a 0 = 1 := (hP 1).1
  have hw (i : NativePatch E) (t : ℝ) (ht : t ∈ activeTime E Q i) :
      W i t ∈ SU2 ∧
      HasDerivWithinAt (W i) (-(coeff E A Q i t * W i t)) (activeTime E Q i) t := by
    rw [← eD i] at ht
    rw [← eD i,← eB i t]
    exact (hP 1).2.1 i t ht
  let Z (i : NativePatch E) (t : ℝ) := asGroup (W i t)
  have he (i : NativePatch E) (t : ℝ) (ht : t ∈ activeTime E Q i) :
      (Z i t : Matrix2) = W i t := asGroup_value _ (hw i t ht).1
  refine ⟨Z,?_,?_,?_,?_⟩
  · apply Subtype.ext
    exact (he a 0 ⟨by norm_num,ha⟩).trans h0
  · intro i t ht
    rw [he i t ht]
    exact (hw i t ht).2.congr (fun s hs => he i s hs) (he i t ht)
  · intro i j t hi hj
    have hi' := hi
    have hj' := hj
    rw [← eD i] at hi'
    rw [← eD j] at hj'
    have hm := (hP 1).2.2 j i t hj' hi'
    rw [eH j i t] at hm
    apply Subtype.ext
    change (Z j t : Matrix2) = changeFrame E Q i j t * (Z i t : Matrix2)
    rw [he j t hj,he i t hi]
    exact hm
  · intro V hv0 hv hvg i t ht
    rw [he i t ht]
    rw [← eD i] at ht
    have inActive (j : NativePatch E) (s : ℝ)
        (hs : s ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ t • (1 : ℝ) ∈ U j}) :
        s ∈ activeTime E Q j := by rw [← eD j]; exact hs
    refine hUnique 1 V ⟨hv0,?_,?_⟩ i t ht
    · intro j s hs'
      have hh := hv j s (inActive j s hs')
      rw [← eD j,← eB j s] at hh
      exact hh
    · intro j k s hj hk
      rw [eH j k s]
      exact hvg k j s (inActive k s hk) (inActive j s hj)

end KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
