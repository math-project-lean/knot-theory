import KnotHolonomy.ProofExecution20261113.OriginalTheActualPlateauGivesBothNormalCurvatureAndReferenceDifferences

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
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalBasePullbackReadsTheActualAmbientCartanDifference
open ASDGeometry

open OriginalTheActualPlateauGivesBothNormalCurvatureAndReferenceDifferences
open OriginalTrivialNormalResidueHasItsActualGlobalGenerator

namespace KnotHolonomy.ProofExecution20261113.OriginalPlateauChartsReadTheShiftedCurvatureAndTheActualReferenceDifference

universe u

-- A point in the plateau is strictly inside the constant interval.
-- Keeping the neighborhood statement avoids having to differentiate a
-- pointwise value of the cutoff when applying the curvature formula.
private theorem cutoff_germ
    (χ : ℝ → ℝ) (δ ρ : ℝ) (hδ : δ < ρ / 2)
    (hχ : ∀ r : ℝ, 0 ≤ r → r ≤ ρ / 2 → χ r = 1)
    (z : Model 4) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hz : normalRadius z < δ) :
    0 < normalRadius z ∧ normalRadius z < ρ / 2 ∧
      (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) := by
  have hp : 0 < normalRadius z := by
    apply Real.sqrt_pos.2
    by_cases h : z 2 = 0
    · have h3 : z 3 ≠ 0 := fun he => hn ⟨h, he⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h3)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hr := hz.trans hδ
  refine ⟨hp, hr, ?_⟩
  filter_upwards [Ioo_mem_nhds hp hr] with r hr'
  exact hχ r hr'.1.le hr'.2.le

-- Antisymmetrizing the derivative of the shifted base form gives the
-- same sign and coefficient as the local curvature of the reference.
private theorem shifted_curvature
    (a A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ) (x : Model 2)
    (ha : ContDiffAt ℝ ∞ a x) (hA : ContDiff ℝ ∞ A) :
    normalCurvatureRead (fun y => a y - omega • A y) x =
      normalCurvatureRead a x - omega * normalCurvatureRead A x := by
  have ha' : DifferentiableAt ℝ a x := ha.differentiableAt (by simp)
  have hA' := hA.differentiable (by simp) x
  have hd : fderiv ℝ (fun y => a y - omega • A y) x =
      fderiv ℝ a x - omega • fderiv ℝ A x :=
    (ha'.hasFDerivAt.sub (hA'.hasFDerivAt.const_smul omega)).fderiv
  unfold normalCurvatureRead
  rw [hd]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

-- For a purely normal vector both base terms vanish independently.
private theorem normal_slot
    (b : Model 2 →L[ℝ] ℝ) (z : Model 4) (omega : ℝ) (v : Model 2) :
    b (baseCoordinates (ASDGeometry.normalInclusion v)) -
      omega * angularCoefficient z (ASDGeometry.normalInclusion v) =
      -(omega * angularCoefficient z (ASDGeometry.normalInclusion v)) := by
  have hz : baseCoordinates (ASDGeometry.normalInclusion v) = 0 := by
    simp [baseCoordinates, ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  rw [hz, map_zero, zero_sub]

-- Subtract the two flat comparisons in the same fiber. This recovers
-- the full correction, including the angular part with its original sign.
private theorem subtract_flat_comparisons
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (x y f h : F) (b omega A θ : ℝ)
    (hx : x - f = (b + omega * A) • h)
    (hy : y - f = (b - omega * θ) • h) :
    x - y = (omega * (θ + A)) • h := by
  calc
    x - y = (x - f) - (y - f) := (sub_sub_sub_cancel_right x y f).symm
    _ = (b + omega * A) • h - (b - omega * θ) • h := by rw [hx, hy]
    _ = (omega * (θ + A)) • h := by
      rw [← sub_smul]
      exact congrArg (fun c : ℝ => c • h) (by ring)

/-- All the charts use the given reduction and the same flat connection.
The last assertion is the section input for reading native matrix columns,
with the endomorphism supplied at the point by the curvature calculation. -/
theorem plateauChartsReadTheShiftedCurvatureAndTheActualReferenceDifference :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let coords := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (coords q v))
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G),
    let T := ⋃ t, (D' t).chart.target
    ∀ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T,hT⟩
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    R.neighborhood = U →
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (s δ ρ : ℝ) (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
      (omega : ℝ),
    0 < δ → δ < ρ / 2 →
    IsOpen V → closure V ⊆ O δ →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t, IsOpen (W t)) →
    (∀ t, ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t)) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ r : ℝ, 0 < r → ((D' t).chart w ∈ O r ↔ normalRadius w < r))) →
    (∀ t, ContDiff ℝ ∞ (A t)) →
    let baseForm := fun (t : Completion.Surface d) (y : Model 2) =>
      (b₀ (L₀ t y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    (∀ t, ContDiffOn ℝ ∞ (baseForm t) (W t)) →
    (∀ r : ℝ, 0 ≤ r → r ≤ ρ / 2 → χ r = 1) →
    (∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D' t) x hx hn)
        (normalChartVector G (D' t) x hx hn v) =
      χ (normalRadius x) *
        (angularCoefficient x v + A t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      α q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ Aref : ASDConfiguration.SmoothSU2Connection E,
    (∀ σ q v, Aref.val.val σ q v = B.val.val σ q v +
      ((α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q) v •
        (show E.Fiber q from H q.val (σ q))) →
    ∀ (t : Completion.Surface d),
    let C := D' t
    let a := baseForm t
    let L := L₀ t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    let q := normalChartPoint G C z hz hn
    ∃ hR : q.val ∈ R.neighborhood,
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let w := fun u => normalChartVector G C z hz hn u
    let inc := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • A t (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
    let ξ := (α q.val).comp inc - omega • η q
    0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2 ∧
    (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) ∧ χ (normalRadius z) = 1 ∧
    ContDiffAt ℝ ∞ (fun y => a y - omega • A t y) (baseCoordinates z) ∧
    normalCurvatureRead (fun y => a y - omega • A t y) (baseCoordinates z) =
      K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z) ∧
    q.val = C.chart z ∧
    φ q.val = baseCoordinates z ∧
    P q.val = L (baseCoordinates z) ∧
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 q.val, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u : Model 4,
      mvfderiv (𝓡 4) φ q.val (inc (w u)) = baseCoordinates u ∧
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) ∧
      α q.val (inc (w u)) - omega * A t (baseCoordinates z) (baseCoordinates u) =
        b' (baseCoordinates u)) ∧
    (∀ u : Model 2, α q.val (inc (w (ASDGeometry.normalInclusion u))) = 0) ∧
    FB q = 0 ∧
    (∀ i j : Fin 4, i < j →
      let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
      let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
      ∀ e : E.AmbientFiber q.val,
        ASDCharacteristicNumbers.ambientCurvatureAction E Abar
          (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
          (FiberBundle.extend SU2Model e) q.val =
          (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
            ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) =
        (b' (ASDGeometry.baseCoordinates (E₄ i)) +
          omega * A t (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) -
        (omega * A t (baseCoordinates z) (baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val) =
        b' (baseCoordinates (E₄ i)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ u : Model 4,
      ξ (w u) = a (baseCoordinates z) (baseCoordinates u) -
        omega * (χ (normalRadius z) *
          (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) ∧
    (∀ u : Model 4, ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) ∧
    (∀ v : Model 2, ξ (w (ASDGeometry.normalInclusion v)) =
      -(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
        Aref.val.val σ q (w u) - B.val.val σ q (w u) =
          (a (baseCoordinates z) (baseCoordinates u) -
            omega * (χ (normalRadius z) *
              (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) •
            (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
      Aref.val.val σ q (w u) - B.val.val σ q (w u) =
        (b' (baseCoordinates u) - omega * angularCoefficient z u) •
          (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q (w₀ i)) =
        (omega * (angularCoefficient z (E₄ i) +
          A t (baseCoordinates z) (baseCoordinates (E₄ i)))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ e : E.Fiber q, ASDReference.residueAction E R ⟨q.val,hR⟩ e = H q.val e) ∧
    ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
      (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
      (∀ (FA : ASDClosedGraph.TwoForm E),
        (∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            ((K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z)) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) →
        ∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            (normalCurvatureRead (fun x => a x - omega • A t x) (baseCoordinates z) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
      ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        Aref.val.val σ q (w₀ i) - B.val.val σ q (w₀ i) =
          ((b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) • H₀)
            (σ q) := by
  intro K d G E coords J H D' T hT hsurf U R hU
    W L₀ P O s δ ρ V b₀ α A χ η omega hδ hρ hV hsub hα hsmooth
    hW hL hsource hP hA baseForm ha hχ hη Abar hbar B hflat hrestrict Aref href
    t C a L z hz hn hv q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  have hbase (x : Model 4) (hx : x ∈ C.chart.source) :
      baseCoordinates x ∈ W t := by
    have hmem : x ∈ (D' t).chart.source := hx
    rw [hsource t] at hmem
    exact hmem.1
  have hproj (x : Model 4) (hx : x ∈ C.chart.source) :
      P (C.chart x) = L (baseCoordinates x) :=
    (hP t x hx).1
  have hfield (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) (y : Completion.Ambient d)
      (hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) y) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => α p (X p)) y :=
    hsmooth.contMDiffAt.comp y hX
  have hr : normalRadius z < δ :=
    ((hP t z hz).2 δ hδ).mp (hsub (subset_closure hv))
  obtain ⟨hpos, hlt, hgerm⟩ := cutoff_germ χ δ ρ hρ hχ z hn hr
  have hone : χ (normalRadius z) = 1 := hχ _ hpos.le hlt.le
  obtain ⟨hR, hread⟩ :=
    theActualPlateauGivesBothNormalCurvatureAndReferenceDifferences.{u}
      G D' hT hsurf hU t (W t) L P V b₀ α (hW t) (hL t) hbase hproj hV hα (ha t)
      hfield Abar hbar B hflat hrestrict omega (A t) z hz hn hv
  refine ⟨hR, ?_⟩
  intro φ w inc FB K₀ b' E₄ w₀ ξ
  obtain ⟨hshift, hpoint, hφ, hPy, has, hloc, hder, hnormal, hzero, hcurv,
    hdiff, hremove, hangular⟩ := hread
  obtain ⟨hfull, hplateau, hconn⟩ := hangular χ η (hη t z hz hn)
  obtain ⟨hraw, hshifted⟩ := hconn Aref (fun σ v => href σ q v)
  have hres (e : E.Fiber q) :
      ASDReference.residueAction E R ⟨q.val,hR⟩ e = H q.val e :=
    (trivial_normal_residue_has_its_actual_global_generator.{u} G U hsurf).2.2.1
      ⟨q.val,hR⟩ e
  have hK := shifted_curvature a (A t) omega (baseCoordinates z) has (hA t)
  refine ⟨hpos, hr, hlt, hgerm, hone, hshift (hA t), hK, hpoint, hφ, hPy,
    has, hloc, hder, hnormal, hzero, hcurv, hdiff, hremove, hfull, hplateau hone,
    ?_, hraw, hshifted hone, ?_, hres, ?_⟩
  · intro v
    exact (hplateau hone (ASDGeometry.normalInclusion v)).trans
      (normal_slot b' z omega v)
  · intro i σ hσ
    let τ : ∀ p, E.Fiber p := fun p => σ p.val
    have hy : Aref.val.val τ q (w₀ i) - B.val.val τ q (w₀ i) =
        (b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) •
          (show E.Fiber q from ASDReference.residueAction E R ⟨q.val,hR⟩ (τ q)) :=
      (hshifted hone τ (E₄ i)).trans (congrArg
        (fun v : E.Fiber q =>
          (b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) • v)
        (hres (τ q)).symm)
    exact subtract_flat_comparisons (F := E.AmbientFiber q.val) (Abar σ q.val (inc (w₀ i)))
      (Aref.val.val τ q (w₀ i)) (B.val.val τ q (w₀ i))
      (ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val))
      (b' (baseCoordinates (E₄ i))) omega
      (A t (baseCoordinates z) (baseCoordinates (E₄ i)))
      (angularCoefficient z (E₄ i)) (hdiff i σ hσ) hy
  · intro H₀ hH
    constructor
    · intro FA hFA i j hij
      rw [hK]
      exact hFA i j hij
    intro i σ _hσ
    have hv : H₀ (σ q) = H q.val (σ q) :=
      (hH (σ q)).trans (hres (σ q))
    exact (hshifted hone σ (E₄ i)).trans (congrArg
      (fun v : E.Fiber q =>
        (b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) • v)
      hv.symm)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let coords := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (coords q v))
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G),
    let T := ⋃ t, (D' t).chart.target
    ∀ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T,hT⟩
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    R.neighborhood = U →
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (s δ ρ : ℝ) (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
      (omega : ℝ),
    0 < δ → δ < ρ / 2 →
    IsOpen V → closure V ⊆ O δ →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t, IsOpen (W t)) →
    (∀ t, ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t)) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ r : ℝ, 0 < r → ((D' t).chart w ∈ O r ↔ normalRadius w < r))) →
    (∀ t, ContDiff ℝ ∞ (A t)) →
    let baseForm := fun (t : Completion.Surface d) (y : Model 2) =>
      (b₀ (L₀ t y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    (∀ t, ContDiffOn ℝ ∞ (baseForm t) (W t)) →
    (∀ r : ℝ, 0 ≤ r → r ≤ ρ / 2 → χ r = 1) →
    (∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D' t) x hx hn)
        (normalChartVector G (D' t) x hx hn v) =
      χ (normalRadius x) *
        (angularCoefficient x v + A t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      α q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ Aref : ASDConfiguration.SmoothSU2Connection E,
    (∀ σ q v, Aref.val.val σ q v = B.val.val σ q v +
      ((α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q) v •
        (show E.Fiber q from H q.val (σ q))) →
    ∀ (t : Completion.Surface d),
    let C := D' t
    let a := baseForm t
    let L := L₀ t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    let q := normalChartPoint G C z hz hn
    ∃ hR : q.val ∈ R.neighborhood,
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let w := fun u => normalChartVector G C z hz hn u
    let inc := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • A t (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
    let ξ := (α q.val).comp inc - omega • η q
    0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2 ∧
    (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) ∧ χ (normalRadius z) = 1 ∧
    ContDiffAt ℝ ∞ (fun y => a y - omega • A t y) (baseCoordinates z) ∧
    normalCurvatureRead (fun y => a y - omega • A t y) (baseCoordinates z) =
      K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z) ∧
    q.val = C.chart z ∧
    φ q.val = baseCoordinates z ∧
    P q.val = L (baseCoordinates z) ∧
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 q.val, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u : Model 4,
      mvfderiv (𝓡 4) φ q.val (inc (w u)) = baseCoordinates u ∧
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) ∧
      α q.val (inc (w u)) - omega * A t (baseCoordinates z) (baseCoordinates u) =
        b' (baseCoordinates u)) ∧
    (∀ u : Model 2, α q.val (inc (w (ASDGeometry.normalInclusion u))) = 0) ∧
    FB q = 0 ∧
    (∀ i j : Fin 4, i < j →
      let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
      let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
      ∀ e : E.AmbientFiber q.val,
        ASDCharacteristicNumbers.ambientCurvatureAction E Abar
          (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
          (FiberBundle.extend SU2Model e) q.val =
          (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
            ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) =
        (b' (ASDGeometry.baseCoordinates (E₄ i)) +
          omega * A t (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) -
        (omega * A t (baseCoordinates z) (baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val) =
        b' (baseCoordinates (E₄ i)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ u : Model 4,
      ξ (w u) = a (baseCoordinates z) (baseCoordinates u) -
        omega * (χ (normalRadius z) *
          (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) ∧
    (∀ u : Model 4, ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) ∧
    (∀ v : Model 2, ξ (w (ASDGeometry.normalInclusion v)) =
      -(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
        Aref.val.val σ q (w u) - B.val.val σ q (w u) =
          (a (baseCoordinates z) (baseCoordinates u) -
            omega * (χ (normalRadius z) *
              (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) •
            (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
      Aref.val.val σ q (w u) - B.val.val σ q (w u) =
        (b' (baseCoordinates u) - omega * angularCoefficient z u) •
          (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q (w₀ i)) =
        (omega * (angularCoefficient z (E₄ i) +
          A t (baseCoordinates z) (baseCoordinates (E₄ i)))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ e : E.Fiber q, ASDReference.residueAction E R ⟨q.val,hR⟩ e = H q.val e) ∧
    ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
      (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
      (∀ (FA : ASDClosedGraph.TwoForm E),
        (∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            ((K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z)) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) →
        ∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            (normalCurvatureRead (fun x => a x - omega • A t x) (baseCoordinates z) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
      ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        Aref.val.val σ q (w₀ i) - B.val.val σ q (w₀ i) =
          ((b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) • H₀)
            (σ q) := plateauChartsReadTheShiftedCurvatureAndTheActualReferenceDifference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPlateauChartsReadTheShiftedCurvatureAndTheActualReferenceDifference
