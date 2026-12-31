import KnotHolonomy.ProofExecution20261113.OriginalAngularCoordinatesRotateOnOverlapsAndEnds
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology ContDiff Manifold Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open CompatibleCover NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalAngularCoordinatesRotateOnOverlapsAndEnds Metric

namespace KnotHolonomy.ProofExecution20261113.OriginalActualNormalFramesGiveSmoothBaseAndCircleChanges

/-- Extend the unit first column by one outside its domain. Smoothness
is claimed only where the orthogonality identity holds. -/
private theorem circleFromColumn
    (U : Set (Model 2)) (u v : Model 2 → ℝ)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hunit : ∀ y ∈ U, u y ^ 2 + v y ^ 2 = 1) :
    ∃ g : Model 2 → Circle,
      ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U ∧
      ContDiffOn ℝ ∞ (fun y => (((g y)⁻¹ : Circle) : ℂ)) U ∧
      ∀ y ∈ U, (g y : ℂ) = (u y : ℂ) + (v y : ℂ) * Complex.I := by
  classical
  let f : Model 2 → ℂ := fun y => (u y : ℂ) + (v y : ℂ) * Complex.I
  have hn (y : Model 2) (hy : y ∈ U) : ‖f y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [f, pow_two] using hunit y hy
  let g : Model 2 → Circle := fun y =>
    if hy : y ∈ U then ⟨f y, mem_sphere_zero_iff_norm.mpr (hn y hy)⟩ else 1
  have he (y : Model 2) (hy : y ∈ U) : (g y : ℂ) = f y := by
    simp [g, hy]
  have hu' : ContDiffOn ℝ ∞ (fun y => (u y : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  have hv' : ContDiffOn ℝ ∞ (fun y => (v y : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hv
  have hf : ContDiffOn ℝ ∞ f U :=
    hu'.add (hv'.mul contDiffOn_const)
  have hg : ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U := hf.congr he
  refine ⟨g, hg, ?_, he⟩
  simp only [Circle.coe_inv]
  exact hg.inv fun y _ => Circle.coe_ne_zero (g y)

/-- Convert the signed component equations into the actual action used
by the branched covering, using its fixed complex coordinate. -/
private theorem rotationFromComponents
    (u v : ℝ) (c : Circle) (w z : Model 2)
    (hc : (c : ℂ) = (u : ℂ) + (v : ℂ) * Complex.I)
    (h₀ : z 0 = u * w 0 - v * w 1)
    (h₁ : z 1 = v * w 0 + u * w 1) :
    z = normalRotation c w := by
  apply normalComplexCLM_injective
  rw [normalRotation_complex, hc, normalComplexCLM_coordinates,
    normalComplexCLM_coordinates, h₀, h₁]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_add, add_zero, mul_one, sub_self]
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_add, add_zero, mul_one, sub_self, add_comm]

/-- Both changes of coordinates describe the same vector in the
quotient fiber. In particular the inverse uses the reciprocal circle
element at the original base coordinate. -/
private theorem fiberChange :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t p : Completion.Surface d) (c : Circle),
    p ∈ localBaseSet d t ∩ localBaseSet d s →
    (c : ℂ) = (frameTransition d t s p 0 0 : ℂ) +
      (frameTransition d t s p 1 0 : ℂ) * Complex.I →
    ∀ v : Model 2,
      normalCoordinates d t p (normalVector d s p v) = normalRotation c v ∧
      normalCoordinates d s p (normalVector d t p v) = normalRotation c⁻¹ v ∧
      normalVector d t p (normalRotation c v) = normalVector d s p v ∧
      normalVector d s p (normalRotation c⁻¹ v) = normalVector d t p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro s t p c hp hc v
  have hs := normalCoordinates_spec d s p hp.2
  have ht := normalCoordinates_spec d t p hp.1
  have hf (w : Model 2) :
      normalCoordinates d t p (normalVector d s p w) = normalRotation c w := by
    have h := (angularCoordinates d).2.1 t s p hp w
    exact rotationFromComponents _ _ c w _ hc h.1 h.2.1
  have hvec (w : Model 2) :
      normalVector d t p (normalRotation c w) = normalVector d s p w := by
    rw [← hf w]
    exact ht.2.1 _
  have hcancel : normalRotation c (normalRotation c⁻¹ v) = v := by
    rw [← normalRotation_mul, mul_inv_cancel, normalRotation_one]
  have hi : normalVector d s p (normalRotation c⁻¹ v) = normalVector d t p v := by
    calc
      normalVector d s p (normalRotation c⁻¹ v) =
          normalVector d t p (normalRotation c (normalRotation c⁻¹ v)) :=
        (hvec _).symm
      _ = normalVector d t p v := congrArg (normalVector d t p) hcancel
  refine ⟨hf v, ?_, hvec v, hi⟩
  rw [← hi]
  exact hs.1 _

/-- Compose the two manifold charts on their full overlap. No global
smoothness of the total functions outside the partial charts is used. -/
private theorem baseChange :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d),
    let S := surfaceChart d s
    let T := surfaceChart d t
    let b := S.trans T.symm
    b.source = S.source ∩ S ⁻¹' localBaseSet d t ∧
    b.target = T.source ∩ T ⁻¹' localBaseSet d s ∧
    ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
    (∀ y ∈ b.source, S y ∈ localBaseSet d t ∩ localBaseSet d s ∧ T (b y) = S y) ∧
    (∀ z ∈ b.target, T z ∈ localBaseSet d s ∩ localBaseSet d t ∧
      S (b.symm z) = T z) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro s t
  let S := surfaceChart d s
  let T := surfaceChart d t
  let b := S.trans T.symm
  have hs := surfaceChart_spec d s
  have ht := surfaceChart_spec d t
  have hsT : S.target = localBaseSet d s := hs.1
  have htT : T.target = localBaseSet d t := ht.1
  have src : b.source = S.source ∩ S ⁻¹' T.target := rfl
  have tgt : b.target = T.source ∩ T ⁻¹' S.target := rfl
  have hbs : b.source ⊆ S.source := fun _ hy => hy.1
  have hbt : b.target ⊆ T.source := fun _ hz => hz.1
  have hST : MapsTo S b.source T.target := fun _ hy => hy.2
  have hTS : MapsTo T b.target S.target := fun _ hz => hz.2
  have hf : ContMDiffOn 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞
      (T.symm ∘ S) b.source :=
    ht.2.2.2.comp (hs.2.2.1.mono hbs) hST
  have hi : ContMDiffOn 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞
      (S.symm ∘ T) b.target :=
    hs.2.2.2.comp (ht.2.2.1.mono hbt) hTS
  refine ⟨src.trans (by rw [htT]), tgt.trans (by rw [hsT]),
    contMDiffOn_iff_contDiffOn.mp hf, contMDiffOn_iff_contDiffOn.mp hi, ?_, ?_⟩
  · intro y hy
    have htt : S y ∈ T.target := hST hy
    have hss : S y ∈ S.target := S.map_source (hbs hy)
    exact ⟨⟨htT ▸ htt, hsT ▸ hss⟩, T.right_inv htt⟩
  · intro z hz
    have hss : T z ∈ S.target := hTS hz
    have htt : T z ∈ T.target := T.map_source (hbt hz)
    exact ⟨⟨hsT ▸ hss, htT ▸ htt⟩, S.right_inv hss⟩

/-- Pull back every entry of the actual frame matrix along the source
chart before selecting the first column. -/
private theorem chartCoefficients :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d),
    let S := surfaceChart d s
    let T := surfaceChart d t
    let b := S.trans T.symm
    (∀ y ∈ b.source, S y ∈ localBaseSet d t ∩ localBaseSet d s) →
    ∃ g : Model 2 → Circle,
      ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) b.source ∧
      ContDiffOn ℝ ∞ (fun y => (((g y)⁻¹ : Circle) : ℂ)) b.source ∧
      ∀ y ∈ b.source, (g y : ℂ) =
        (frameTransition d t s (S y) 0 0 : ℂ) +
        (frameTransition d t s (S y) 1 0 : ℂ) * Complex.I := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro s t
  let S := surfaceChart d s
  let T := surfaceChart d t
  let b := S.trans T.symm
  intro hST
  have hs : b.source ⊆ S.source := fun _ hy => hy.1
  have hm : MapsTo S b.source (localBaseSet d t ∩ localBaseSet d s) :=
    fun {y} hy => hST y hy
  have hS : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ S b.source :=
    (surfaceChart_spec d s).2.2.1.mono hs
  have hmat := frameTransition_spec d t s
  have hd (i j : Fin 2) : ContDiffOn ℝ ∞
      (fun y => frameTransition d t s (S y) i j) b.source :=
    contMDiffOn_iff_contDiffOn.mp ((hmat.1 i j).comp hS hm)
  apply circleFromColumn b.source _ _ (hd 0 0) (hd 1 0)
  intro y hy
  exact (hmat.2 (S y) (hm hy)).2.2.2.2

/-- The full overlap is the common open set for the matrix, the
circle-valued coefficient and both normal coordinate identities. -/
theorem actualNormalFramesGiveSmoothBaseAndCircleChanges :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d) (x : Model 2),
    x ∈ (surfaceChart d s).source →
    surfaceChart d s x ∈ localBaseSet d t ∩ localBaseSet d s →
    let S := surfaceChart d s
    let T := surfaceChart d t
    let b := S.trans T.symm
    ∃ g : Model 2 → Circle,
      x ∈ b.source ∧ b x ∈ b.target ∧
      b.source = S.source ∩ S ⁻¹' localBaseSet d t ∧
      b.target = T.source ∩ T ⁻¹' localBaseSet d s ∧
      ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) b.source ∧
      ContDiffOn ℝ ∞ (fun y => (((g y)⁻¹ : Circle) : ℂ)) b.source ∧
      ContDiffOn ℝ ∞ (fun z => (g (b.symm z) : ℂ)) b.target ∧
      ContDiffOn ℝ ∞ (fun z => (((g (b.symm z))⁻¹ : Circle) : ℂ)) b.target ∧
      (∀ y ∈ b.source,
        S y ∈ localBaseSet d t ∩ localBaseSet d s ∧
        T (b y) = S y ∧
        (g y : ℂ) = (frameTransition d t s (S y) 0 0 : ℂ) +
          (frameTransition d t s (S y) 1 0 : ℂ) * Complex.I ∧
        ∀ v : Model 2,
          normalCoordinates d t (S y) (normalVector d s (S y) v) =
            normalRotation (g y) v ∧
          normalCoordinates d s (S y) (normalVector d t (S y) v) =
            normalRotation (g y)⁻¹ v ∧
          normalVector d t (S y) (normalRotation (g y) v) =
            normalVector d s (S y) v ∧
          normalVector d s (S y) (normalRotation (g y)⁻¹ v) =
            normalVector d t (S y) v) ∧
      (∀ z ∈ b.target,
        T z ∈ localBaseSet d s ∩ localBaseSet d t ∧
        S (b.symm z) = T z ∧
        ∀ v : Model 2,
          normalCoordinates d s (T z) (normalVector d t (T z) v) =
            normalRotation (g (b.symm z))⁻¹ v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro s t x hx hp
  let S := surfaceChart d s
  let T := surfaceChart d t
  let b := S.trans T.symm
  obtain ⟨hs, ht, hf, hi, hST, hTS⟩ := baseChange d s t
  have hxb : x ∈ b.source := by
    rw [show b.source = S.source ∩ S ⁻¹' localBaseSet d t from hs]
    exact ⟨hx, hp.1⟩
  obtain ⟨g, hg, hgi, he⟩ :=
    chartCoefficients d s t (fun y hy => (hST y hy).1)
  have hback : MapsTo b.symm b.target b.source :=
    fun _ hz => b.map_target hz
  have hbase : ContDiffOn ℝ ∞ b.symm b.target := hi
  have hco : ContDiffOn ℝ ∞ (fun z => (g (b.symm z) : ℂ)) b.target :=
    hg.comp hbase hback
  have hico : ContDiffOn ℝ ∞
      (fun z => (((g (b.symm z))⁻¹ : Circle) : ℂ)) b.target :=
    hgi.comp hbase hback
  refine ⟨g, hxb, b.map_source hxb, hs, ht, hf, hi, hg, hgi, hco, hico, ?_, ?_⟩
  · intro y hy
    have hy' := hST y hy
    exact ⟨hy'.1, hy'.2, he y hy,
      fiberChange d s t (S y) (g y) hy'.1 (he y hy)⟩
  · intro z hz
    have hz' := hTS z hz
    have hzS : b.symm z ∈ b.source := b.map_target hz
    have he' : (g (b.symm z) : ℂ) =
        (frameTransition d t s (T z) 0 0 : ℂ) +
        (frameTransition d t s (T z) 1 0 : ℂ) * Complex.I := by
      have h : S (b.symm z) = T z := hz'.2
      have he'' : (g (b.symm z) : ℂ) =
          (frameTransition d t s (S (b.symm z)) 0 0 : ℂ) +
          (frameTransition d t s (S (b.symm z)) 1 0 : ℂ) * Complex.I :=
        he _ hzS
      rw [h] at he''
      exact he''
    refine ⟨hz'.1, hz'.2, ?_⟩
    intro v
    exact (fiberChange d s t (T z) (g (b.symm z))
      ⟨hz'.1.2, hz'.1.1⟩ he' v).2.1

end KnotHolonomy.ProofExecution20261113.OriginalActualNormalFramesGiveSmoothBaseAndCircleChanges
