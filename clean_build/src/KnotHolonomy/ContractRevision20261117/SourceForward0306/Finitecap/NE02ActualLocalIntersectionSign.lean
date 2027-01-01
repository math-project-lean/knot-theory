import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualPhysicalGraphJet


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance cp043IntersectBAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp043IntersectBAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp043IntersectBAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp043IntersectBAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp043IntersectBAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp043IntersectBAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















set_option backward.isDefEq.respectTransparency false
open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "Cₚ" => positiveFrameCover x d n S hn D7 P₀
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7
local notation "A₀" => TE09ActualNormal.normalAtlas x d n S hn D7
private abbrev cp043CanonicalBasis : Module.Basis (Fin 2) ℝ V2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
local notation "E₂" => cp043CanonicalBasis
local instance cp043CompactSigma : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
local instance cp043HausdorffSigma : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion

private def cp043_tangentFirstBlock (t : ℝ) (L : V2 →L[ℝ] V2) :
    (V2 × V2) →ₗ[ℝ] (V2 × V2) :=
  ((LinearMap.fst ℝ V2 V2) + (LinearMap.snd ℝ V2 V2)).prod
    ((t • L.toLinearMap).comp (LinearMap.snd ℝ V2 V2))

private theorem cp043_tangentFirstBlock_det (t : ℝ) (L : V2 →L[ℝ] V2) :
    LinearMap.det (cp043_tangentFirstBlock t L) = t^2 * L.det := by
  classical
  let b : Module.Basis (Fin 2) ℝ V2 := E₂
  let C := b.prod b
  have hM : LinearMap.toMatrix C C (cp043_tangentFirstBlock t L) =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
        (t • LinearMap.toMatrix b b L.toLinearMap) := by
    ext i j
    cases i <;> cases j <;>
      simp [C,cp043_tangentFirstBlock,LinearMap.toMatrix_apply,Matrix.one_apply,Matrix.fromBlocks,
        Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr,Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd,Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,
        Finsupp.single_apply,eq_comm]
  rw [← LinearMap.det_toMatrix C, hM,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_smul,Fintype.card_fin,LinearMap.det_toMatrix] <;> rfl

/-- The actual ordered pair of the original inclusion and push-off has
literal nonzero local intersection determinant using the original
positive tangent-first orientation. -/
theorem actualNormalGraph_localIntersectionSign
    (c : Sigma) (hc : c ∈ (U₀).centers) (t : ℝ) (ht : 0 < t) (y : Sigma)
    (hy : y ∈ ((U₀).patch c).val.innerOpen)
    (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros)
    (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z) :
    ∃ (j : (A₀).Index) (hj : y ∈ ((A₀).chart j).base.source)
      (E : (V2 × V2) ≃ₗ[ℝ] V4),
    let a := (A₀).chart j
    let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
    let b := (af.tangentFrame y).symm.toContinuousLinearMap
    let L := fderiv ℝ (a.coefficient σ₀) (a.base y)
    let I : V2 →L[ℝ] V4 := mfderiv I2 I4 (Subtype.val : Sigma → X) y
    let G : V2 →L[ℝ] V4 := mfderiv I2 I4 (actualScaledNormalGraph x d n S hn D7 g D5 t) y
    let J : (V2 × V2) →ₗ[ℝ] V4 :=
      (I.comp b).toLinearMap.comp (LinearMap.fst ℝ V2 V2) +
        (G.comp b).toLinearMap.comp (LinearMap.snd ℝ V2 V2)
    let detJ := LinearMap.det (E.symm.toLinearMap.comp J)
    let z : (TE09.actual x d n S hn D7).2.Z := ⟨y,((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz⟩
    (actualGP02 x d n S).positive y.val
      (fun k : Fin 4 => E ((((E₂).prod E₂).reindex finSumFinEquiv) k)) ∧
    actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y
      (fun k => b (E₂ k)) ∧
    detJ = t^2 * L.det ∧ detJ ≠ 0 ∧
    SignType.sign detJ = SignType.sign ((TE09.actual x d n S hn D7).2.verticalDerivative z).det := by
  obtain ⟨j,hj,hRead,hOrient,hReg,hSign⟩ :=
    actualNormalGraph_zeroPhysicalDerivative x d n S hn D7 g D5 c hc t y hy hz hg
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let a := (A₀).chart j
  let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
  let b := (af.tangentFrame y).symm
  let T := (E₂).map b.toLinearEquiv
  let C := (Cₚ).frame i y
  let N := TE09.LocalFrame.basis C
  let L := fderiv ℝ (a.coefficient σ₀) (a.base y)
  let Q := actualOrthogonalRepresentative x d n S hn D7 P₀ g D5 y
  let I : V2 →L[ℝ] V4 := mfderiv I2 I4 (Subtype.val : Sigma → X) y
  let G : V2 →L[ℝ] V4 := mfderiv I2 I4 (actualScaledNormalGraph x d n S hn D7 g D5 t) y
  let J : (V2 × V2) →ₗ[ℝ] V4 :=
    (I.comp b.toContinuousLinearMap).toLinearMap.comp (LinearMap.fst ℝ V2 V2) +
      (G.comp b.toContinuousLinearMap).toLinearMap.comp (LinearMap.snd ℝ V2 V2)
  have hi : y ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hy)
  have hp := (actualFrameCover x d n S hn D7 P₀).signedSource_subset
    (actualNormalForm x d n S hn D7 P₀) i.1 i.2 hi
  let Sα := actualBaseChange x d n S i.1 y
  let Sβ := actualAmbientChange x d n S i.1 y
  have hα : Sα.IsInvertible := actualBaseChange_invertible x d n S hn D7 P₀ i.1 y hp.1.1
  have hβ : Sβ.IsInvertible := actualAmbientChange_invertible x d n S hn D7 P₀ i.1 y hp.1.2
  let Ea := ContinuousLinearEquiv.equivOfInverse' Sα Sα.inverse hα.self_comp_inverse hα.inverse_comp_self
  let Eb := ContinuousLinearEquiv.equivOfInverse' Sβ Sβ.inverse hβ.self_comp_inverse hβ.inverse_comp_self
  let K := actualNormalExpFullZeroBlockEquiv x d n S hn D7 P₀ g D5 i y hi
  let E : (V2 × V2) ≃ₗ[ℝ] V4 :=
    (LinearEquiv.prodCongr (b.toLinearEquiv.trans Ea.toLinearEquiv) (LinearEquiv.refl ℝ V2)).trans
      (K.toLinearEquiv.trans (actualNormalExpChartEncoding.toLinearEquiv.trans Eb.symm.toLinearEquiv))
  have hE (w : V2 × V2) : E w = I (b w.1) + Q (C.symm w.2) := by
    change Sβ.inverse (actualNormalExpChartEncoding (K.toContinuousLinearMap (Sα (b w.1),w.2))) = _
    rw [actualNormalExpFullZeroBlockEquiv_exact x d n S hn D7 P₀ g D5 i y hi]
    have hh := actualNormalExpPhysicalZeroDerivative_readback x d n S hn D7 P₀ g D5 i y hi (b w.1) (C.symm w.2)
    change Sβ.inverse (actualNormalExpChartEncoding
      (actualNormalExpFullZeroBlock x d n S hn D7 P₀ g D5 i y (Sα (b w.1),C (C.symm w.2)))) = _ at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh
  have haPos :
      (actualGP02 x d n S).positive y.val
        (fun k : Fin 4 => E ((((E₂).prod E₂).reindex finSumFinEquiv) k)) := by
    have heq : (fun k : Fin 4 => E ((((E₂).prod E₂).reindex finSumFinEquiv) k)) =
        (fun k : Fin 4 => I (((T.prod N).reindex finSumFinEquiv k).1) +
          Q (((T.prod N).reindex finSumFinEquiv k).2)) := by
      funext k
      rw [hE]
      simp only [Module.Basis.reindex_apply]
      cases h : (finSumFinEquiv : (Fin 2 ⊕ Fin 2) ≃ Fin 4).symm k <;> simp [T,N,TE09.LocalFrame.basis,h]
    rw [heq]
    exact hOrient
  have hbPos := TE09ActualNormal.normalAtlas_base_calibrated x d n S hn D7 j y hj
  have hrel : E.symm.toLinearMap.comp J = cp043_tangentFirstBlock t L := by
    apply LinearMap.ext
    intro w
    apply E.injective
    change E (E.symm (J w)) = E ((cp043_tangentFirstBlock t L) w)
    rw [E.apply_symm_apply,hE]
    let b₀ : V2 →L[ℝ] V2 := b.toContinuousLinearMap
    have hR : G (b₀ w.2) = I (b₀ w.2) + Q (t • C.symm (L w.2)) := hRead w.2
    change I (b₀ w.1) + G (b₀ w.2) =
      I (b₀ (w.1 + w.2)) + Q (C.symm (t • L w.2))
    rw [hR,b₀.map_add,I.map_add,C.symm.map_smul,add_assoc]
  have hdet : LinearMap.det (E.symm.toLinearMap.comp J) = t^2 * L.det := by
    rw [hrel,cp043_tangentFirstBlock_det]
  have hLdet : L.det ≠ 0 := (P018.TE09.affinePlane_bijective_iff_det_ne_zero L).mp hReg
  have htSq : 0 < t^2 := pow_pos ht 2
  have hNZ : LinearMap.det (E.symm.toLinearMap.comp J) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (ne_of_gt htSq) hLdet
  refine ⟨j,hj,E,haPos,hbPos,hdet,hNZ,?_⟩
  rw [hdet,sign_mul]
  have hs : SignType.sign (t^2) = 1 := by
    change (if 0 < t^2 then (1 : SignType) else if t^2 < 0 then -1 else 0) = 1
    rw [if_pos htSq]
  rw [hs,one_mul]
  exact hSign

#print axioms actualNormalGraph_localIntersectionSign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
