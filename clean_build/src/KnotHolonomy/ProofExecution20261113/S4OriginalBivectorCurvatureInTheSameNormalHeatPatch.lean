import KnotHolonomy.ProofExecution20261113.S4NativeStereographicGaugeCurvature
import KnotHolonomy.ProofExecution20261113.S4SameNormalHeatFrameAndItsActualConnection

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalBivectorCurvatureInTheSameNormalHeatPatch

universe u

private abbrev Sphere4 := S4StereographicMetric.S4
private abbrev NormalPair := S4StereographicMetric.E4 × S4StereographicMetric.E4
private abbrev GaugeMat := Matrix (Fin 2) (Fin 2) ℂ

local instance gaugeChartedSpace : ChartedSpace GaugeMat GaugeMat := chartedSpaceSelf _

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B765:{label}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bb8df9f82180_B765_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem original_ambient_pullback (c : Bool) {Ω : Set NormalPair} (hΩ : IsOpen Ω)
    (F : NormalPair → E4) (N : NormalPair → Sphere4)
    (hF : ContDiffOn ℝ ∞ F Ω)
    (hEq : ∀ z ∈ Ω, sphereMap c (F z) = N z) :
    ContDiffOn ℝ ∞ (fun z => (N z : E5)) Ω ∧
    ∀ z ∈ Ω, ∀ v : NormalPair,
      fderiv ℝ (fun z => (N z : E5)) z v =
        ambientDerivative c (F z) (fderiv ℝ F z v) := by
  have hSigma : ContDiff ℝ ∞ (S4StereographicMetric.sigma c) := by
    have hι : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : Sphere4 → E5) := contMDiff_coe_sphere
    exact (hι.comp (sphereMap_smooth c ∞)).contDiff
  have hCongr : EqOn (fun z => (N z : E5)) (S4StereographicMetric.sigma c ∘ F) Ω := by
    intro z hz
    exact congrArg Subtype.val (hEq z hz).symm
  refine ⟨(hSigma.comp_contDiffOn hF).congr hCongr, ?_⟩
  intro z hz v
  have he : (fun z => (N z : E5)) =ᶠ[𝓝 z] (S4StereographicMetric.sigma c ∘ F) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hCongr hw
  have hfAt : DifferentiableAt ℝ F z :=
    ((hF z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_comp z (hSigma.differentiable (by simp) (F z)) hfAt]
  rfl

private theorem first_slot_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : NormalPair → W) (z : NormalPair) (v : E4)
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z (v, (0 : E4)) = fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 v := by
  rcases z with ⟨x,y⟩
  have hg : HasFDerivAt (fun t : E4 => (t,y)) (ContinuousLinearMap.inl ℝ E4 E4) x :=
    hasFDerivAt_prodMk_left x y
  have hf' : HasFDerivAt f (fderiv ℝ f (x,y)) ((fun t : E4 => (t,y)) x) := hf.hasFDerivAt
  have h := hf'.comp x hg
  exact (congrArg (fun T : E4 →L[ℝ] W => T v) h.fderiv).symm

private theorem stereo_tangent_pullback_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Bool) {Ω : Set X} {F v : X → E4} (hF : ContDiffOn ℝ ∞ F Ω) (hv : ContDiffOn ℝ ∞ v Ω) :
    ContMDiffOn 𝓘(ℝ, X) (𝓡 4).tangent ∞
      (fun z => (⟨sphereMap c (F z), nativeTangent c (F z) (v z)⟩ :
        TangentBundle (𝓡 4) Sphere4)) Ω := by
  let I := 𝓘(ℝ, E4)
  let pair : X → ModelProd E4 E4 := fun z => (F z, v z)
  have hPair : ContMDiffOn 𝓘(ℝ, X) I.tangent ∞ pair Ω := by
    rw [show I.tangent = 𝓘(ℝ, E4 × E4) from modelWithCornersSelf_prod.symm]
    exact (hF.prodMk hv).contMDiffOn
  have hT := (sphereMap_smooth c ∞).contMDiff_tangentMap (m := ∞) (by simp)
  exact hT.comp_contMDiffOn
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I) (n := ∞)).comp_contMDiffOn hPair)

private theorem tangent_total_value (c : Bool) (x v : E4) (q : Sphere4)
    (hq : sphereMap c x = q) (d : E5) (hd : d = ambientDerivative c x v) :
    (⟨q, S4NativeProjectedConnection.tangentProjection q d⟩ : TangentBundle (𝓡 4) Sphere4) =
      ⟨sphereMap c x, nativeTangent c x v⟩ := by
  subst q
  rw [hd]
  have hCol : S4OutwardNativeOrientation.ambientColumn (sphereMap c x)
      (nativeTangent c x v) = ambientDerivative c x v :=
    (native_metric c x v v).1
  rw [← hCol, S4NativeProjectedConnection.projection_values.2]

private theorem basis_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E4 →ₗ[ℝ] F) (v : E4) :
    L v = ∑ i : Fin 4, v i • L (S4StereographicMetric.basis i) := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hb : (∑ i : Fin 4, v i • S4StereographicMetric.basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis] using h
  calc
    _ = L (∑ i : Fin 4, v i • S4StereographicMetric.basis i) := congrArg L hb.symm
    _ = _ := by simp only [map_sum, map_smul]

private def tangentRead (c : Bool) (x : E4) :
    E4 →ₗ[ℝ] TangentSpace (𝓡 4) (sphereMap c x) :=
  (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x).toLinearMap.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap

private def gammaLinear (E : ASDSectors.NativeSU2Bundle.{u} Sphere4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (a p : Sphere4) :
    TangentSpace (𝓡 4) p →ₗ[ℝ] GaugeMat where
  toFun := S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
  map_add' v w := by
    apply Matrix.ext
    intro i j
    simp [S4FundamentalConnectionCoordinates.fundamentalGamma]
  map_smul' r v := by
    apply Matrix.ext
    intro i j
    simp [S4FundamentalConnectionCoordinates.fundamentalGamma,
      ContinuousLinearMap.map_smul_of_tower]

private theorem bivector_tangent_transport
    (O : Set Sphere4)
    (K : (p : Sphere4) → p ∈ O →
      (⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) →ₗ[ℝ] GaugeMat)
    (c : Bool) (x u v : E4) (p : Sphere4) (h : sphereMap c x = p)
    (hp : p ∈ O) (hx : sphereMap c x ∈ O)
    (du dv : E5) (hu : du = ambientDerivative c x u) (hv : dv = ambientDerivative c x v) :
    K p hp (exteriorPower.ιMulti ℝ 2
      ![S4NativeProjectedConnection.tangentProjection p du,
        S4NativeProjectedConnection.tangentProjection p dv]) =
    K (sphereMap c x) hx (exteriorPower.ιMulti ℝ 2
      ![nativeTangent c x u,nativeTangent c x v]) := by
  subst p
  have huCol : S4OutwardNativeOrientation.ambientColumn (sphereMap c x) (nativeTangent c x u) =
      ambientDerivative c x u := (native_metric c x u u).1
  have hvCol : S4OutwardNativeOrientation.ambientColumn (sphereMap c x) (nativeTangent c x v) =
      ambientDerivative c x v := (native_metric c x v v).1
  rw [hu, hv, ← huCol, ← hvCol]
  simp only [S4NativeProjectedConnection.projection_values.2]

run_cmd recordBoundary "ORIGINAL_TANGENT_AND_CONNECTION_LINEARITY"

private def slicedDirection (P : E4 → E4) (i : Fin 4) (x : E4) : E4 :=
  fderiv ℝ P x (S4StereographicMetric.basis i)

private def pulled (P : E4 → E4) (γ : Fin 4 → E4 → GaugeMat) (i : Fin 4) (x : E4) : GaugeMat :=
  ∑ k : Fin 4, slicedDirection P i x k • γ k (P x)

private def weighted (u v : E4) (Q : Fin 4 → Fin 4 → GaugeMat) : GaugeMat :=
  ∑ k : Fin 4, ∑ l : Fin 4, (u k * v l) • Q k l

private theorem weighted_swap (u v : E4) (Q : Fin 4 → Fin 4 → GaugeMat) :
    weighted u v Q = weighted v u (fun k l => Q l k) := by
  unfold weighted
  calc
    _ = ∑ l : Fin 4, ∑ k : Fin 4, (u k * v l) • Q k l := Finset.sum_comm
    _ = _ := by simp_rw [mul_comm (u _) (v _)]

private theorem weighted_add (u v : E4) (P Q : Fin 4 → Fin 4 → GaugeMat) :
    weighted u v (fun k l => P k l + Q k l) = weighted u v P + weighted u v Q := by
  simp only [weighted, smul_add, Finset.sum_add_distrib]

private theorem weighted_sub (u v : E4) (P Q : Fin 4 → Fin 4 → GaugeMat) :
    weighted u v (fun k l => P k l - Q k l) = weighted u v P - weighted u v Q := by
  simp only [weighted, smul_sub, Finset.sum_sub_distrib]

private theorem weighted_mul (u v : E4) (A B : Fin 4 → GaugeMat) :
    (∑ k : Fin 4, u k • A k) * (∑ l : Fin 4, v l • B l) =
      weighted u v (fun k l => A k * B l) := by
  unfold weighted
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem derivative_of_pullback
    (P : E4 → E4) (γ : Fin 4 → E4 → GaugeMat) (x : E4)
    (hP : ContDiffAt ℝ ∞ P x) (hγ : ∀ k, DifferentiableAt ℝ (γ k) (P x))
    (i j : Fin 4) :
    fderiv ℝ (pulled P γ j) x (S4StereographicMetric.basis i) =
      weighted (slicedDirection P i x) (slicedDirection P j x)
        (fun k l => fderiv ℝ (γ l) (P x) (S4StereographicMetric.basis k)) +
      ∑ l : Fin 4, (fderiv ℝ (fderiv ℝ P) x
        (S4StereographicMetric.basis i) (S4StereographicMetric.basis j)) l • γ l (P x) := by
  let b := S4StereographicMetric.basis
  have hdP := hP.differentiableAt (by simp)
  have hDD : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hDir :
      HasFDerivAt (slicedDirection P j) ((fderiv ℝ (fderiv ℝ P) x).flip (b j)) x := by
    have h := hDD.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) x)
    rw [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  let pr (l : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj l
  have hWeight (l : Fin 4) :
      HasFDerivAt (fun y => slicedDirection P j y l)
        ((pr l).comp ((fderiv ℝ (fderiv ℝ P) x).flip (b j))) x :=
    (pr l).hasFDerivAt.comp x hDir
  have hChainDiff (l : Fin 4) : DifferentiableAt ℝ (fun y => γ l (P y)) x := (hγ l).comp x hdP
  have hChain (l : Fin 4) :
      fderiv ℝ (fun y => γ l (P y)) x (b i) =
        ∑ k : Fin 4, slicedDirection P i x k • fderiv ℝ (γ l) (P x) (b k) := by
    rw [show (fun y => γ l (P y)) = γ l ∘ P from rfl, fderiv_comp x (hγ l) hdP]
    exact basis_apply (fderiv ℝ (γ l) (P x)).toLinearMap (slicedDirection P i x)
  let term (l : Fin 4) (y : E4) := slicedDirection P j y l • γ l (P y)
  have hsum : fderiv ℝ (fun y => ∑ l : Fin 4, term l y) x =
      ∑ l : Fin 4, fderiv ℝ (term l) x :=
    fderiv_fun_sum (u := Finset.univ) (A := term)
      (fun l _ => (hWeight l).differentiableAt.smul (hChainDiff l))
  change (fderiv ℝ (fun y => ∑ l : Fin 4, term l y) x) (b i) = _
  rw [hsum, sum_apply]
  dsimp only [term]
  simp_rw [fderiv_fun_smul (hWeight _).differentiableAt (hChainDiff _),
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, (hWeight _).fderiv, hChain]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, pr,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1
  exact weighted_swap (slicedDirection P j x) (slicedDirection P i x)
    (fun l k => fderiv ℝ (γ l) (P x) (b k))

private def coordinateCurvature (γ : Fin 4 → E4 → GaugeMat) (i j : Fin 4) (x : E4) : GaugeMat :=
  fderiv ℝ (γ j) x (S4StereographicMetric.basis i) -
    fderiv ℝ (γ i) x (S4StereographicMetric.basis j) + γ i x * γ j x - γ j x * γ i x

private theorem pullback_curvature
    (P : E4 → E4) (γ : Fin 4 → E4 → GaugeMat) (x : E4)
    (hP : ContDiffAt ℝ ∞ P x) (hγ : ∀ k, DifferentiableAt ℝ (γ k) (P x))
    (i j : Fin 4) :
    coordinateCurvature (pulled P γ) i j x =
      weighted (slicedDirection P i x) (slicedDirection P j x)
        (fun k l => coordinateCurvature γ k l (P x)) := by
  let b := S4StereographicMetric.basis
  let u := slicedDirection P i x
  let v := slicedDirection P j x
  let H := fun i j : Fin 4 => ∑ l : Fin 4,
    (fderiv ℝ (fderiv ℝ P) x (b i) (b j)) l • γ l (P x)
  have hH : H j i = H i j := by
    have h := (hP.isSymmSndFDerivAt (by simp)).eq (b j) (b i)
    unfold H
    rw [h]
  let G := fun k l : Fin 4 => fderiv ℝ (γ l) (P x) (b k)
  let Q := fun k l : Fin 4 => γ k (P x) * γ l (P x)
  have hPi : fderiv ℝ (pulled P γ j) x (b i) = weighted u v G + H i j :=
    derivative_of_pullback P γ x hP hγ i j
  have hPj : fderiv ℝ (pulled P γ i) x (b j) =
      weighted u v (fun k l => G l k) + H i j := by
    have h : fderiv ℝ (pulled P γ i) x (b j) = weighted v u G + H j i :=
      derivative_of_pullback P γ x hP hγ j i
    rw [hH, weighted_swap v u G] at h
    exact h
  have hQi : pulled P γ i x * pulled P γ j x = weighted u v Q :=
    weighted_mul u v (fun k => γ k (P x)) (fun k => γ k (P x))
  have hQj : pulled P γ j x * pulled P γ i x = weighted u v (fun k l => Q l k) :=
    (weighted_mul v u (fun k => γ k (P x)) (fun k => γ k (P x))).trans (weighted_swap v u Q)
  change (fderiv ℝ (pulled P γ j) x (b i) - fderiv ℝ (pulled P γ i) x (b j) +
      pulled P γ i x * pulled P γ j x - pulled P γ j x * pulled P γ i x) = _
  rw [hPi, hPj, hQi, hQj]
  have hCancel : weighted u v G + H i j - (weighted u v (fun k l => G l k) + H i j) =
      weighted u v G - weighted u v (fun k l => G l k) := by abel
  rw [hCancel, ← weighted_sub, ← weighted_add, ← weighted_sub]
  rfl

run_cmd recordBoundary "MIXED_HESSIAN_CANCELS_IN_ORIGINAL_PULLBACK"

private theorem exterior_pair_expansion {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : (⋀[ℝ]^2 V) →ₗ[ℝ] GaugeMat) (L : E4 →ₗ[ℝ] V) (u v : E4) :
    K (exteriorPower.ιMulti ℝ 2 ![L u,L v]) =
      weighted u v (fun k l => K (exteriorPower.ιMulti ℝ 2
        ![L (S4StereographicMetric.basis k),L (S4StereographicMetric.basis l)])) := by
  let f := (K.compAlternatingMap (exteriorPower.ιMulti ℝ 2)).toMultilinearMap
  let L₀ := (f.toLinearMap ![(0 : V),L v] 0).comp L
  let L₁ (x : E4) := (f.toLinearMap ![L x,(0 : V)] 1).comp L
  have h₀ (x : E4) : L₀ x = K (exteriorPower.ιMulti ℝ 2 ![L x,L v]) := by
    change f (Function.update ![(0 : V),L v] 0 (L x)) = f ![L x,L v]
    congr 1
    funext i
    fin_cases i <;> simp
  have h₁ (x y : E4) : L₁ x y = K (exteriorPower.ιMulti ℝ 2 ![L x,L y]) := by
    change f (Function.update ![L x,(0 : V)] 1 (L y)) = f ![L x,L y]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [← h₀ u, basis_apply L₀ u]
  apply Finset.sum_congr rfl
  intro k _
  rw [h₀, ← h₁ _ v, basis_apply (L₁ _) v, Finset.smul_sum]
  simp only [h₁, smul_smul]

run_cmd recordBoundary "TWO_ORIGINAL_EXTERIOR_SLOTS_EXPANDED"

set_option linter.unusedTactic false in
theorem the_original_bivector_curvature_is_the_same_normal_heat_curvature :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a : S4StereographicMetric.S4) (c : Bool),
  let Z := S4StereographicMetric.E4 × S4StereographicMetric.E4;
  let E4 := S4StereographicMetric.E4;
  let E5 := S4StereographicMetric.E5;
  let M2 := Matrix (Fin 2) (Fin 2) ℂ;
  let b := S4StereographicMetric.basis;
  ∀ (Ω : Set Z) (N : Z → S4StereographicMetric.S4) (F : Z → E4), IsOpen Ω →
    ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ Ω, S4StereographicMetric.sphereMap c (F z) = N z) →
    (∀ z ∈ Ω, N z ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) →
  let nD := fun (i : Fin 4) (z : Z) =>
    fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (b i);
  let tN := fun (i : Fin 4) (z : Z) =>
    S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
  let γG := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N z) (tN i z);
  let dG := fun (i : Fin 4) (f : Z → M2) (z : Z) => fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (b i);
  let FG := fun (i j : Fin 4) (z : Z) =>
    dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z;
  (∀ i, ContDiffOn ℝ ∞ (γG i) Ω) ∧
  ∀ z ∈ Ω, ∀ (hp : N z ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (i j : Fin 4),
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a (N z) hp
      (exteriorPower.ιMulti ℝ 2 ![tN i z,tN j z]) = FG i j z := by
  intro E A hA hC a c Z E4 E5 M2 b Ω N F hΩ hF hEq hChart nD tN γG dG FG
  let dF (i : Fin 4) (z : Z) : E4 := fderiv ℝ F z (b i, 0)
  have hDF (i : Fin 4) : ContDiffOn ℝ ∞ (dF i) Ω :=
    (hF.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨hNSmooth, hNJac⟩ := original_ambient_pullback c hΩ F N hF hEq
  have hN (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      nD i z = ambientDerivative c (F z) (dF i z) := by
    have hND : DifferentiableAt ℝ (fun q : Z => (N q : E5)) z :=
      ((hNSmooth z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    exact (first_slot_deriv (fun q : Z => (N q : E5)) z (b i) hND).symm.trans
      (hNJac z hz (b i,0))
  have hT (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      (⟨N z,tN i z⟩ : TangentBundle (𝓡 4) Sphere4) =
        ⟨sphereMap c (F z),nativeTangent c (F z) (dF i z)⟩ :=
    tangent_total_value c (F z) (dF i z) (N z) (hEq z hz) (nD i z) (hN i z hz)
  let gaugeOnTangent (t : TangentBundle (𝓡 4) Sphere4) : M2 :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a t.proj t.snd
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let γ (i : Fin 4) (x : E4) : M2 :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (sphereMap c x)
      (nativeTangent c x (b i))
  have hGamma := S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA a
  have hGammaNormal (i : Fin 4) : ContDiffOn ℝ ∞ (γG i) Ω := by
    have ht : ContMDiffOn 𝓘(ℝ, Z) (𝓡 4).tangent ∞
        (fun z => (⟨N z,tN i z⟩ : TangentBundle (𝓡 4) Sphere4)) Ω :=
      (stereo_tangent_pullback_smooth c hF (hDF i)).congr (fun z hz => hT i z hz)
    have hm : MapsTo (fun z => (⟨N z,tN i z⟩ : TangentBundle (𝓡 4) Sphere4)) Ω
        ((fun t : TangentBundle (𝓡 4) Sphere4 => t.proj) ⁻¹' e.baseSet) :=
      fun z hz => hChart z hz
    exact (hGamma.comp ht hm).contDiffOn
  let O := sphereMap c ⁻¹' e.baseSet
  have hO : IsOpen O := e.open_baseSet.preimage (sphereMap_smooth c ∞).continuous
  have hGammaStereo (i : Fin 4) : ContDiffOn ℝ ∞ (γ i) O := by
    have ht : ContMDiffOn 𝓘(ℝ, E4) (𝓡 4).tangent ∞
        (fun x => (⟨sphereMap c x,nativeTangent c x (b i)⟩ : TangentBundle (𝓡 4) Sphere4)) O :=
      stereo_tangent_pullback_smooth c contDiffOn_id contDiffOn_const
    have hm : MapsTo (fun x => (⟨sphereMap c x,nativeTangent c x (b i)⟩ :
        TangentBundle (𝓡 4) Sphere4)) O
        ((fun t : TangentBundle (𝓡 4) Sphere4 => t.proj) ⁻¹' e.baseSet) := fun _ hx => hx
    exact (hGamma.comp ht hm).contDiffOn
  have hGammaValue (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      γG i z = ∑ k : Fin 4, dF i z k • γ k (F z) := by
    calc
      _ = (gammaLinear E A a (sphereMap c (F z))).comp (tangentRead c (F z)) (dF i z) :=
        congrArg gaugeOnTangent (hT i z hz)
      _ = _ := basis_apply ((gammaLinear E A a _).comp (tangentRead c (F z))) (dF i z)
  run_tac do liftM (recordBoundary "ACTUAL_STEREOGRAPHIC_AND_NORMAL_GAMMA")
  refine ⟨hGammaNormal, ?_⟩
  intro z hz hp i j
  let P (x : E4) : E4 := F (x,z.2)
  let q := F z
  have hq : q ∈ O := by
    change sphereMap c (F z) ∈ e.baseSet
    rw [hEq z hz]
    exact hp
  let Ωs : Set E4 := (fun x => (x,z.2)) ⁻¹' Ω
  have hΩs : IsOpen Ωs := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hzS : z.1 ∈ Ωs := hz
  have hP : ContDiffAt ℝ ∞ P z.1 :=
    ((hF z hz).contDiffAt (hΩ.mem_nhds hz)).comp z.1
      (contDiffAt_id.prodMk contDiffAt_const)
  have hDP (i : Fin 4) (x : E4) (hx : x ∈ Ωs) :
      dF i (x,z.2) = slicedDirection P i x := by
    have hD : DifferentiableAt ℝ F (x,z.2) :=
      ((hF _ hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    exact first_slot_deriv F (x,z.2) (b i) hD
  have hAgree (i : Fin 4) : (fun x : E4 => γG i (x,z.2)) =ᶠ[𝓝 z.1] pulled P γ i := by
    filter_upwards [hΩs.mem_nhds hzS] with x hx
    rw [hGammaValue i (x,z.2) hx, hDP i x hx]
    rfl
  have hDiff (i j : Fin 4) : dG i (γG j) z = fderiv ℝ (pulled P γ j) z.1 (b i) :=
    congrArg (fun L : E4 →L[ℝ] M2 => L (b i)) (hAgree j).fderiv_eq
  have hVal (k : Fin 4) : γG k z = pulled P γ k z.1 := (hAgree k).self_of_nhds
  have hFG : FG i j z = coordinateCurvature (pulled P γ) i j z.1 := by
    change dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z = _
    rw [hDiff, hDiff, hVal i, hVal j]
    rfl
  have hγD (k : Fin 4) : DifferentiableAt ℝ (γ k) (P z.1) :=
    ((hGammaStereo k q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have hCalc : FG i j z = weighted (dF i z) (dF j z)
      (fun k l => coordinateCurvature γ k l q) := by
    rw [hFG, pullback_curvature P γ z.1 hP hγD i j, hDP i z.1 hzS, hDP j z.1 hzS]
  let K (p : Sphere4) (hp : p ∈ e.baseSet) :
      (⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) →ₗ[ℝ] M2 :=
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
  let L := tangentRead c q
  have hStereo (k l : Fin 4) :
      K (sphereMap c q) hq (exteriorPower.ιMulti ℝ 2 ![L (b k),L (b l)]) =
        coordinateCurvature γ k l q :=
    S4NativeStereographicGaugeCurvature.original_native_gauge_curvature_in_stereographic_coordinates
      E A hA hC a c q hq k l
  calc
    _ = K (sphereMap c q) hq (exteriorPower.ιMulti ℝ 2 ![L (dF i z),L (dF j z)]) :=
      bivector_tangent_transport e.baseSet K c q (dF i z) (dF j z) (N z)
        (hEq z hz) hp hq (nD i z) (nD j z) (hN i z hz) (hN j z hz)
    _ = weighted (dF i z) (dF j z) (fun k l => coordinateCurvature γ k l q) :=
      (exterior_pair_expansion (K (sphereMap c q) hq) L (dF i z) (dF j z)).trans
        (congrArg (weighted (dF i z) (dF j z)) (funext fun k => funext fun l => hStereo k l))
    _ = _ := hCalc.symm

run_cmd recordBoundary "SAME_B210_CURVATURE_IN_THE_FIXED_SLICE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalBivectorCurvatureInTheSameNormalHeatPatch
