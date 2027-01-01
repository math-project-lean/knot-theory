import KnotHolonomy.ContractRevision20261025.NativePaperMeridianODE

/-! Exact frame and path calculus for the unchanged geometric meridian output.
Frame and meridian existence remain separate original goals. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261025.NativePaperFrameCalculus
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions

theorem inverseWeyl_first :
    matrixOnVector weylInverse (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  unfold matrixOnVector
  ext i
  fin_cases i <;> norm_num [weylInverse,Fin.sum_univ_two]

theorem inverseWeyl_second :
    matrixOnVector weylInverse (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      -EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  unfold matrixOnVector
  ext i
  fin_cases i <;> norm_num [weylInverse,Fin.sum_univ_two]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem paperSection_first (F : NativeLocalFrame S) :
    localFrameSection S F true 0 = localFrameSection S F false 1 := by
  funext q
  unfold localFrameSection
  simp only [Bool.false_eq_true, ↓reduceIte, inverseWeyl_first]

theorem paperSection_second (F : NativeLocalFrame S) :
    localFrameSection S F true 1 = -localFrameSection S F false 0 := by
  funext q
  unfold localFrameSection
  by_cases hq : q ∈ F.domain
  · simp only [dite_eq_left hq, Bool.false_eq_true, ↓reduceIte,
      inverseWeyl_second, map_neg, Pi.neg_apply]
  · simp only [dite_eq_right hq, Pi.neg_apply, neg_zero]

theorem section_smoothAt (F : NativeLocalFrame S) (paper : Bool) (j : Fin 2)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ F.domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (ASDConfiguration.sectionTotal S.bundle (localFrameSection S F paper j)) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let v : ASDSectors.SU2Model := if paper then
    matrixOnVector weylInverse (EuclideanSpace.basisFun (Fin 2) ℂ j)
    else EuclideanSpace.basisFun (Fin 2) ℂ j
  have h := F.inverse_smooth.comp
    (contMDiff_id.prodMk (contMDiff_const : ContMDiff (𝓡 4) 𝓘(ℝ,ASDSectors.SU2Model) ∞
      (fun _ : F.domain => v)))
  have he : (fun p : F.domain =>
      ASDConfiguration.sectionTotal S.bundle (localFrameSection S F paper j) p.val) =
      (fun p : F.domain =>
        (⟨p.val,(F.coordinates p).symm v⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) := by
    funext p
    unfold ASDConfiguration.sectionTotal localFrameSection
    simp only [dite_eq_left p.property]
    rfl
  apply (contMDiffAt_subtype_iff (x := (⟨q,hq⟩ : F.domain))).mp
  rw [he]
  exact h.contMDiffAt

theorem connection_paperSection_second (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (q : ASDGeometry.Complement S.completion) (hq : q ∈ F.domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    A.val.val (localFrameSection S F true 1) q =
      -A.val.val (localFrameSection S F false 0) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [paperSection_second]
  have h := A.val.val.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
    ((section_smoothAt S F false 0 q hq).mdifferentiableAt (by simp))
  have hn := h
  simp only [neg_smul,one_smul] at hn
  rw [hn]
  ext v
  change (-1 : ℝ) • (A.val.val (localFrameSection S F false 0) q v) =
    -(A.val.val (localFrameSection S F false 0) q v)
  exact neg_one_smul ℝ (A.val.val (localFrameSection S F false 0) q v)

theorem reversePath_derivative
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) (t : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (paperMeridian gamma) t 1 =
      -(mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma (2*Real.pi-t) 1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hr := ((hasDerivAt_id t).const_sub (2*Real.pi)).hasFDerivAt.hasMFDerivAt
  have hg := (hgamma.mdifferentiable (by simp) (2*Real.pi-t)).hasMFDerivAt
  have hc := hg.comp t hr
  change (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (gamma ∘ (fun x : ℝ => 2*Real.pi-x)) t) 1 = _
  rw [hc.mfderiv]
  change (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma (2*Real.pi-t)) ((1:ℝ) • (-1:ℝ)) = _
  rw [one_smul,map_neg]

/-- The actual connection in the actual reversed Weyl frame has the original
paper coefficient; both signs are derived on the same physical connection. -/
theorem actual_coefficient (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain)
    (hsmooth : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) (t : ℝ) :
    actualPaperConnectionPathCoefficient S A F gamma hgamma t =
      paperMeridianConnection (connectionPathCoefficient S A F gamma hgamma) t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hsec := connection_paperSection_second S A F (gamma (2*Real.pi-t))
    (hgamma (2*Real.pi-t))
  ext i j
  unfold actualPaperConnectionPathCoefficient
  rw [reversePath_derivative S gamma hsmooth]
  unfold paperMeridianConnection paperMatrix connectionPathCoefficient paperMeridian matrixOnVector
  fin_cases i <;> fin_cases j <;>
    simp [paperSection_first S F,hsec,weylMatrix,weylInverse,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_two,map_neg,
      ContinuousLinearMap.map_neg]

end KnotHolonomy.ContractRevision20261025.NativePaperFrameCalculus
