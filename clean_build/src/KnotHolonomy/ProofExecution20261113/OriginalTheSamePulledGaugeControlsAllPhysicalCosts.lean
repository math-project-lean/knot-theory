import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
import KnotHolonomy.ProofExecution20261113.TrueComplementPullbackAndGaugeCurvatureOnOpenCoordinateGerms
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.ProofExecution20261113.TrueComplementPullbackAndGaugeCurvatureOnOpenCoordinateGerms
open private Raw Smooth Read D from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private spin δ unitarity spin_norm spin_mul spin_grad spin_sm spin_sub from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Frame Frame.D Frame.op Frame.π Frame.smooth Frame.inv Frame.G Frame.unit
  Frame.gs Frame.deriv Frame.pullback from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private readA from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private E e AM size from
  KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
open private pack unpack unpack_trace from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts

section

variable {K : Representative} {U : Set (Complement K)}
    {ρ : ℍ →L[ℝ] Matrix2} {ψ : Matrix2 →L[ℝ] ℍ} {J : SmoothConnection K}

private def d (F : Frame U (readA ψ J)) (x v : E) :=
  mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v

private structure Pulled (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (A J : SmoothConnection K) (F : Frame U (readA ψ J)) (a : AM) : Prop where
  sm : ∀ x ∈ (Frame.D F), ContDiffAt ℝ ∞ a x
  su : ∀ x ∈ (Frame.D F), ∀ v, a x v ∈ su2
  coeff : ∀ x ∈ (Frame.D F), ∀ v, a x v = ρ (spin ((Frame.G F) x)
    (readA ψ A ((Frame.π F) x) (d F x v) - readA ψ J ((Frame.π F) x) (d F x v)))
  curv : ∀ x ∈ (Frame.D F), ∀ v w, matrixFormCurvature a x v w =
    ρ (spin ((Frame.G F) x) (ψ (complementCurvature K A.val ((Frame.π F) x) (d F x v) (d F x w))))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem pull (h : Read ρ ψ) (A J : SmoothConnection K) (F : Frame U (readA ψ J)) :
    ∃ a : AM, Pulled ρ ψ A J F a := by
  classical
  rcases h with ⟨_,_,_,hψ,hm,_,_,hsu,_,hρ,hg⟩
  have hu (x) (hx : x ∈ (Frame.D F)) : ρ ((Frame.G F) x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (hsu _).2 (by rw [Quaternion.normSq_eq_norm_mul_self,(Frame.unit F) x hx,one_mul])
  let G : E → SU2 := fun x => if hx : x ∈ (Frame.D F) then ⟨ρ ((Frame.G F) x),hu x hx⟩ else 1
  have hG (x) (hx : x ∈ (Frame.D F)) : (G x).val = ρ ((Frame.G F) x) := by simp [G,hx]
  have he (x) (hx : x ∈ (Frame.D F)) : (fun y => (G y).val) =ᶠ[𝓝 x] ρ ∘ (Frame.G F) := by
    filter_upwards [(Frame.op F).mem_nhds hx] with y hy
    exact hG y hy
  have hs (x) (hx : x ∈ (Frame.D F)) : ContDiffAt ℝ ∞ (fun y => (G y).val) x :=
    (ρ.contDiff.contDiffAt.comp x ((Frame.gs F) x hx)).congr_of_eventuallyEq (he x hx)
  have hinv (x) (hx : x ∈ (Frame.D F)) : ((G x)⁻¹ : SU2).val = ρ (star ((Frame.G F) x)) := by
    have hi := (hg (G x)).2.2
    rw [hG x hx,hψ] at hi
    exact (hg ((G x)⁻¹)).1.symm.trans (congrArg ρ hi)
  let A₁ := coordinatePullback (𝓡 3) A.val (Frame.π F)
  let a := gaugeTransformForm A₁ G
  have hactual := the_true_coordinate_pullback_and_its_gauge_transform_have_the_actual_curvatures_on_every_open_germ
    K A (Frame.D F) (Frame.π F) G (Frame.op F) (Frame.smooth F) hs
  refine ⟨a,fun x hx => (hactual x hx).2.1,fun x hx v => ((hactual x hx).2.2.1 v).2,?_,?_⟩
  · intro x hx v
    have hd : fderiv ℝ (fun y => (G y).val) x v =
        ρ ((Frame.G F) x) * J.val ((Frame.π F) x) (d F x v) := by
      rw [(he x hx).fderiv_eq,fderiv_comp x ρ.differentiableAt
        (((Frame.gs F) x hx).differentiableAt (by simp)),ρ.fderiv,
        ContinuousLinearMap.comp_apply,(Frame.deriv F) _ hx,hm]
      change ρ ((Frame.G F) x) * ρ (ψ (J.val ((Frame.π F) x) (d F x v))) = _
      rw [(hρ _ (J.property.1 _ _)).1]
    change gaugeTransformForm A₁ G x v = _
    rw [gaugeTransformForm_apply,hG _ hx,hinv _ hx,hd,spin,hm,hm,map_sub]
    change ρ ((Frame.G F) x) * A.val ((Frame.π F) x) (d F x v) * ρ (star ((Frame.G F) x)) -
        ρ ((Frame.G F) x) * J.val ((Frame.π F) x) (d F x v) * ρ (star ((Frame.G F) x)) =
        ρ ((Frame.G F) x) * (ρ (ψ (A.val ((Frame.π F) x) (d F x v))) -
          ρ (ψ (J.val ((Frame.π F) x) (d F x v)))) * ρ (star ((Frame.G F) x))
    rw [(hρ _ (A.property.1 _ _)).1,(hρ _ (J.property.1 _ _)).1,mul_sub,sub_mul]
  · intro x hx v w
    have hc := complementCurvature_mem_su2 K A.val A.property.1 A.property.2
      ((Frame.π F) x) (d F x v) (d F x w)
    have conjugate (Y : Matrix2) (hY : Y ∈ su2) :
        (G x).val * Y * ((G x)⁻¹ : SU2).val = ρ (spin ((Frame.G F) x) (ψ Y)) := by
      rw [hG x hx,hinv x hx,spin,hm,hm,(hρ Y hY).1]
    have hcurv := (hactual x hx).2.2.2.2 v w
    have hconj := conjugate (complementCurvature K A.val ((Frame.π F) x)
      (d F x v) (d F x w)) hc
    unfold d at hconj
    exact hcurv.trans hconj

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem invariant_row (F : Frame U (readA ψ J)) (A : SmoothConnection K)
    (T : E ≃ₗᵢ[ℝ] E) (x : E) (hx : T x ∈ (Frame.D F))
    (he : (Frame.π F) ∘ T =ᶠ[𝓝 x] (Frame.π F)) (v : E) :
    readA ψ A ((Frame.π F) (T x)) (d F (T x) (T v)) = readA ψ A ((Frame.π F) x) (d F x v) := by
  let L : E →L[ℝ] E := T.toContinuousLinearEquiv.toContinuousLinearMap
  let P : E → E →L[ℝ] Matrix2 := coordinatePullback (𝓡 3) A.val (Frame.π F)
  have readP (y z : E) : readA ψ A ((Frame.π F) y) (d F y z) = ψ (P y z) := by
    unfold P readA d
    exact congrArg ψ (coordinatePullback_apply (𝓡 3) A.val (Frame.π F) y z).symm
  have hπ : (Frame.π F) ∘ L =ᶠ[𝓝 x] (Frame.π F) := he
  have hc := coordinatePullback_comp (𝓡 3) A.val (Frame.π F) L x
    (((Frame.smooth F) (T x) hx).mdifferentiableAt (by simp)) L.differentiableAt
  have hh : pullbackForm L P x = P x :=
    hc.symm.trans (coordinatePullback_congr_of_eventuallyEq (𝓡 3) A.val hπ)
  have hL := pullbackForm_apply L P x v
  rw [L.fderiv] at hL
  have hv : P (L x) (L v) = P x v :=
    hL.symm.trans (congrArg (fun N : E →L[ℝ] Matrix2 => N v) hh)
  rw [readP (T x) (T v),readP x v]
  exact congrArg ψ hv

private theorem equivariant (h : Read ρ ψ) (A : SmoothConnection K) (F : Frame U (readA ψ J))
    (a : AM) (ha : Pulled ρ ψ A J F a)
    (T : E ≃ₗᵢ[ℝ] E) (σ : SU2) (hT : MapsTo T (Frame.D F) (Frame.D F))
    (hπ : ∀ x ∈ (Frame.D F), (Frame.π F) (T x) = (Frame.π F) x)
    (hG : ∀ x ∈ (Frame.D F), (Frame.G F) (T x) = ψ σ.val * (Frame.G F) x)
    (x : E) (hx : x ∈ (Frame.D F)) (v : E) :
    a (T x) (T v) = σ.val * a x v * (σ⁻¹ : SU2).val := by
  rcases h with ⟨_,_,_,_,hm,_,_,_,_,_,hg⟩
  have he : (Frame.π F) ∘ T =ᶠ[𝓝 x] (Frame.π F) :=
    Filter.eventually_of_mem ((Frame.op F).mem_nhds hx) hπ
  have hi : ρ (star (ψ σ.val)) = (σ⁻¹ : SU2).val := by
    rw [← (hg σ).2.2,(hg (σ⁻¹)).1]
  rw [ha.coeff _ (hT hx),ha.coeff x hx,hG x hx,
    invariant_row F A T x (hT hx) he v,invariant_row F J T x (hT hx) he v,spin_mul]
  rw [spin,hm,hm,(hg σ).1,hi]

section

variable {O : Set (Complement K)} {B : Raw K}

private theorem spin_prod {a : ℍ} (ha : ‖a‖ = 1) (u v : ℍ) :
    spin a (u*v) = spin a u * spin a v := by
  calc
    _ = a * u * (star a * a) * v * star a := by
      rw [(unitarity ha).1,mul_one]
      simp only [spin,mul_assoc]
    _ = _ := by simp only [spin,mul_assoc]

private theorem split_defect (A B : Raw K) (g : Complement K → ℍ)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    δ B A g p v = D B g p v - g p * (A p v - B p v) := by
  unfold δ D
  rw [mul_sub]
  abel

private theorem preserve_error (F : Frame O B) (W : Set E) (hW : IsOpen W) (hWD : W ⊆ (Frame.D F))
    (V : E → ℍ) (g : Complement K → ℍ) (hg : ∀ p ∈ (Frame.π F) '' W, Smooth g p)
    (hV : ∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x)))
    (A : Raw K) (x : E) (hx : x ∈ W) (v : E) :
    let p := (Frame.π F) x
    let w := mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v
    ‖δ B A g p w‖ =
      ‖fderiv ℝ V x v - V x * spin ((Frame.G F) x) (A p w - B p w)‖ := by
  intro p w
  obtain ⟨s,hs,hr,hl⟩ := (Frame.inv F) x (hWD hx)
  have hsx : s p = x := hl.eq_of_nhds
  have hsd : s p ∈ (Frame.D F) := by rw [hsx]; exact hWD hx
  obtain ⟨hL,hu,hd⟩ := (Frame.pullback F) s p hs hsd hr
  have hg' := hg p ⟨x,hx,rfl⟩
  let H := fun q => spin (((Frame.G F) ∘ s) q) (g q)
  have hH : Smooth H p := spin_sm hL hg'
  have he : V =ᶠ[𝓝 x] H ∘ (Frame.π F) := by
    filter_upwards [hW.mem_nhds hx,hl] with z hz hz'
    change s ((Frame.π F) z) = z at hz'
    simp only [comp_apply,H,hz',hV z hz]
  have hf : fderiv ℝ V x v = spin ((Frame.G F) x) (D B g p w) := by
    have hc := mvfderiv_comp_apply x (hH.mdifferentiableAt (by simp))
      (((Frame.smooth F) _ (hWD hx)).mdifferentiableAt (by simp)) v
    rw [mvfderiv_eq_fderiv] at hc
    have hsp := spin_grad 0 B hL hg' hu w (hd w)
    change D (0 : Raw K) H p w = spin ((Frame.G F) (s p)) (D B g p w) at hsp
    rw [hsx] at hsp
    have hz : D (0 : Raw K) H p w = mvfderiv (𝓡 3) H p w := by simp [D]
    rw [hz] at hsp
    rw [he.fderiv_eq]
    exact hc.trans hsp
  rw [hf,hV _ hx,← spin_prod ((Frame.unit F) _ (hWD hx)),← spin_sub,
    spin_norm ((Frame.unit F) _ (hWD hx)),split_defect]

end

private theorem residual_identity (h : Read ρ ψ) (A : SmoothConnection K) (F : Frame U (readA ψ J))
    (a : AM) (ha : Pulled ρ ψ A J F a)
    (W : Set E) (hW : IsOpen W) (hWD : W ⊆ (Frame.D F))
    (V : E → ℍ) (g : Complement K → ℍ) (hg : ∀ p ∈ (Frame.π F) '' W, Smooth g p)
    (hV : ∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x)))
    (x : E) (hx : x ∈ W) (v : E) :
    ‖δ (readA ψ J) (readA ψ A) g ((Frame.π F) x) (d F x v)‖ =
      ‖fderiv ℝ V x v - V x * ψ (a x v)‖ := by
  rcases h with ⟨_,_,_,hψ,_⟩
  rw [ha.coeff x (hWD hx),hψ]
  exact preserve_error F W hW hWD V g hg hV (readA ψ A) x hx v

private abbrev row (ν : ℕ) (p : Complement K) := patchedConeFrame K (ν : ℝ) 1 p
private abbrev vel (π₀ : E → Complement K) (x v : E) := mfderiv 𝓘(ℝ,E) (𝓡 3) π₀ x v

private def Forward (ν : ℕ) (π₀ : E → Complement K) (D : Set E) (C : ℝ) :=
  ∀ x ∈ D, ∀ v : E, ∃ c : Fin 3 → ℝ, vel π₀ x v = ∑ i, c i • row ν (π₀ x) i ∧
    ∀ i, |c i| ≤ C * ‖v‖

private def Backward (ν : ℕ) (π₀ : E → Complement K) (D : Set E) (C : ℝ) :=
  ∀ x ∈ D, ∀ i, ∃ v : E, vel π₀ x v = row ν (π₀ x) i ∧ ‖v‖ ≤ C

private def unpackCost := ‖unpack.toContinuousLinearMap‖

private theorem unpack_nn : 0 ≤ unpackCost := norm_nonneg _

private theorem traceBound (a : Fin 3 → Matrix2) (i : Fin 3) :
    ‖a i‖ ≤ unpackCost * ‖traceRows a‖ := by
  have hu : unpack.toContinuousLinearMap (traceRows a) = a := unpack_trace a
  have hh := unpack.toContinuousLinearMap.le_opNorm (traceRows a)
  rw [hu] at hh
  exact (norm_le_pi_norm a i).trans hh

private theorem by_three {p : Complement K} (ν : ℕ)
    (L : TangentSpace (𝓡 3) p →L[ℝ] Matrix2) (M : ℝ) (_hM : 0 ≤ M)
    (hb : ∀ i, ‖L (row ν p i)‖ ≤ M)
    (w : TangentSpace (𝓡 3) p) (c : Fin 3 → ℝ) (D : ℝ)
    (hw : w = ∑ i, c i • row ν p i) (hc : ∀ i, |c i| ≤ D) :
    ‖L w‖ ≤ 3 * D * M := by
  rw [hw,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, D * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc i) (hb i) (norm_nonneg _) ((abs_nonneg _).trans (hc i))
    _ = _ := by simp [Finset.sum_const,mul_assoc]

private theorem connection_rows (ν : ℕ) (A J : SmoothConnection K) (p : Complement K) (i : Fin 3) :
    ‖A.val p (row ν p i) - J.val p (row ν p i)‖ ≤
      unpackCost * ‖formRows ν A p - formRows ν J p‖ := by
  let a := fun j => A.val p (row ν p j)
  let b := fun j => J.val p (row ν p j)
  have he : traceRows (a-b) = formRows ν A p - formRows ν J p := map_sub pack a b
  rw [← he]
  exact traceBound (a-b) i

private theorem curvature_rows (ν : ℕ) (A : SmoothConnection K) (p : Complement K) (i j : Fin 3) :
    ‖complementCurvature K A.val p (row ν p i) (row ν p j)‖ ≤
      unpackCost * ‖spatialRows ν A p‖ := by
  let T := complementCurvature K A.val p
  let r := row ν p
  have hu (i : Fin 3) : ‖T (r (coneHodgeFirst i)) (r (coneHodgeSecond i))‖ ≤
      unpackCost * ‖spatialRows ν A p‖ :=
    traceBound (fun k => T (r (coneHodgeFirst k)) (r (coneHodgeSecond k))) i
  have h0 (x) : T x x = 0 := complementCurvature_self K A.val p x
  have hswap (x y) : T x y = - T y x := by
    have h := h0 (x+y)
    simp only [map_add,_root_.add_apply,h0,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)
  have hpair : ∀ i j : Fin 3, i = j ∨
      (∃ k, coneHodgeFirst k = i ∧ coneHodgeSecond k = j) ∨
        ∃ k, coneHodgeFirst k = j ∧ coneHodgeSecond k = i := by decide
  change ‖T (r i) (r j)‖ ≤ _
  rcases hpair i j with h | ⟨k,h,k'⟩ | ⟨k,h,k'⟩
  · rw [h,h0,norm_zero]
    exact mul_nonneg unpack_nn (norm_nonneg _)
  · rw [← h,← k']
    exact hu k
  · rw [hswap,norm_neg,← h,← k']
    exact hu k

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem pulled_control {ρ : ℍ →L[ℝ] Matrix2} {ψ : Matrix2 →L[ℝ] ℍ}
    (ν : ℕ) (A J : SmoothConnection K) (F : Frame U (readA ψ J)) (a : AM)
    (ha : Pulled ρ ψ A J F a) (D : Set E) (hD : D ⊆ (Frame.D F))
    (C : ℝ) (hC : 0 ≤ C) (hf : Forward ν (Frame.π F) D C) :
    let R := ‖ρ‖ * ‖ψ‖ * unpackCost
    ∀ x ∈ D, ‖a x‖ ≤ 3 * C * R * ‖formRows ν A ((Frame.π F) x) - formRows ν J ((Frame.π F) x)‖ ∧
      size a x ≤ 9 * C ^ 2 * R * ‖spatialRows ν A ((Frame.π F) x)‖ := by
  intro R x hx
  let p := (Frame.π F) x
  have hspin (Y : Matrix2) (M : ℝ) (hY : ‖Y‖ ≤ M) :
      ‖ρ (spin ((Frame.G F) x) (ψ Y))‖ ≤ ‖ρ‖ * (‖ψ‖ * M) := by
    have hy := (ψ.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY ψ.opNorm_nonneg)
    refine (ρ.le_opNorm (spin ((Frame.G F) x) (ψ Y))).trans (mul_le_mul_of_nonneg_left ?_ ρ.opNorm_nonneg)
    rw [spin_norm ((Frame.unit F) x (hD hx))]
    exact hy
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg ρ.opNorm_nonneg ψ.opNorm_nonneg) unpack_nn
  have h3 : 0 ≤ 3 * C := mul_nonneg (by norm_num) hC
  constructor
  · let B := ‖formRows ν A p - formRows ν J p‖
    have hB : 0 ≤ B := norm_nonneg (formRows ν A p - formRows ν J p)
    refine (a x).opNorm_le_bound (mul_nonneg (mul_nonneg h3 hR) hB) ?_
    intro v
    obtain ⟨c,hv,hc⟩ := hf x hx v
    let Y : Matrix2 := A.val p (d F x v) - J.val p (d F x v)
    have ht : ‖Y‖ ≤ 3 * (C * ‖v‖) * (unpackCost * B) :=
      by_three (p := p) ν (A.val p - J.val p) (unpackCost * B)
        (mul_nonneg unpack_nn hB) (connection_rows ν A J p) (d F x v) c (C * ‖v‖) hv hc
    have scale (r s u b c₀ z : ℝ) :
        r * (s * (3 * (c₀ * z) * (u * b))) = 3 * c₀ * (r * s * u) * b * z := by ring
    have hy : readA ψ A p (d F x v) - readA ψ J p (d F x v) = ψ Y :=
      (map_sub ψ (A.val p (d F x v)) (J.val p (d F x v))).symm
    have hcoeff : a x v = ρ (spin ((Frame.G F) x) (ψ Y)) :=
      (ha.coeff x (hD hx) v).trans (congrArg (fun z : ℍ => ρ (spin ((Frame.G F) x) z)) hy)
    have hb := hspin Y (3 * (C * ‖v‖) * (unpackCost * B)) ht
    exact (congrArg (fun Z : Matrix2 => ‖Z‖) hcoeff).trans_le (hb.trans_eq (scale ‖ρ‖ ‖ψ‖ unpackCost B C ‖v‖))
  · have hv (i) : ∃ c : Fin 3 → ℝ, d F x (e i) = ∑ k, c k • row ν p k ∧ ∀ k, |c k| ≤ C := by
      obtain ⟨c,he,hc⟩ := hf x hx (e i)
      have hu : ‖e i‖ = 1 := by simp [e]
      refine ⟨c,he,?_⟩
      intro k
      exact (hc k).trans_eq (by rw [hu,mul_one])
    let T := complementCurvature K A.val p
    let B := ‖spatialRows ν A p‖
    let N := unpackCost * B
    have hB : 0 ≤ B := norm_nonneg (spatialRows ν A p)
    have hN : 0 ≤ N := mul_nonneg unpack_nn hB
    have hbound : 0 ≤ 9 * C ^ 2 * R * B :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) hR) hB
    have scale (r s u b c₀ : ℝ) :
        r * (s * (3 * c₀ * (3 * c₀ * (u * b)))) = 9 * c₀ ^ 2 * (r * s * u) * b := by ring
    unfold size
    refine (pi_norm_le_iff_of_nonneg hbound).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hbound).mpr fun j => ?_
    obtain ⟨c,hi,hc⟩ := hv i
    obtain ⟨d',hj,hd⟩ := hv j
    have ht (k) : ‖T (row ν p k) (d F x (e j))‖ ≤ 3 * C * N :=
      by_three ν (T (row ν p k)) N hN (curvature_rows ν A p k) (d F x (e j)) d' C hj hd
    let Y : Matrix2 := T (d F x (e i)) (d F x (e j))
    have h0 (u) : T u u = 0 := complementCurvature_self K A.val p u
    have hswap (u v : TangentSpace (𝓡 3) p) : ‖T u v‖ = ‖T v u‖ := by
      have h := h0 (u + v)
      simp only [map_add,_root_.add_apply,h0,zero_add,add_zero] at h
      have he : T u v = - T v u :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)
      rw [he,norm_neg]
    have ht' (k) : ‖T (d F x (e j)) (row ν p k)‖ ≤ 3 * C * N :=
      (hswap (d F x (e j)) (row ν p k)).trans_le (ht k)
    have hh : ‖Y‖ ≤ 3 * C * (3 * C * N) :=
      (hswap (d F x (e i)) (d F x (e j))).trans_le
        (by_three (p := p) ν (T (d F x (e j))) (3 * C * N) (mul_nonneg h3 hN)
          ht' (d F x (e i)) c C hi hc)
    change ‖matrixFormCurvature a x (e i) (e j)‖ ≤ _
    have hcurv : matrixFormCurvature a x (e i) (e j) = ρ (spin ((Frame.G F) x) (ψ Y)) :=
      ha.curv x (hD hx) (e i) (e j)
    have hb := hspin Y (3 * C * (3 * C * N)) hh
    exact (congrArg (fun Z : Matrix2 => ‖Z‖) hcurv).trans_le (hb.trans_eq (scale ‖ρ‖ ‖ψ‖ unpackCost B C))

end

theorem pulled_rows :
    ∀ {K : Representative} {U : Set (Complement K)}
      (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ (A J : SmoothConnection K) (F : Frame U (readA ψ J)),
    let velocity := fun (x v : E) => mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v
    ∃ a : AM, (∀ x ∈ (Frame.D F), ContDiffAt ℝ ∞ a x) ∧
      (∀ x ∈ (Frame.D F), ∀ v, a x v ∈ su2) ∧
      (∀ x ∈ (Frame.D F), ∀ v, a x v = ρ (spin ((Frame.G F) x)
        (readA ψ A ((Frame.π F) x) (velocity x v) - readA ψ J ((Frame.π F) x) (velocity x v)))) ∧
      (∀ x ∈ (Frame.D F), ∀ v w, matrixFormCurvature a x v w =
        ρ (spin ((Frame.G F) x) (ψ (complementCurvature K A.val ((Frame.π F) x) (velocity x v) (velocity x w))))) ∧
      (∀ (T : E ≃ₗᵢ[ℝ] E) (σ : SU2), MapsTo T (Frame.D F) (Frame.D F) →
        (∀ x ∈ (Frame.D F), (Frame.π F) (T x) = (Frame.π F) x) →
        (∀ x ∈ (Frame.D F), (Frame.G F) (T x) = ψ σ.val * (Frame.G F) x) →
        ∀ x ∈ (Frame.D F), ∀ v, a (T x) (T v) = σ.val * a x v * (σ⁻¹ : SU2).val) ∧
      (∀ W : Set E, IsOpen W → W ⊆ (Frame.D F) →
        ∀ (V : E → ℍ) (g : Complement K → ℍ), (∀ p ∈ (Frame.π F) '' W, Smooth g p) →
        (∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x))) →
        ∀ x ∈ W, ∀ v, ‖δ (readA ψ J) (readA ψ A) g ((Frame.π F) x) (velocity x v)‖ =
          ‖fderiv ℝ V x v - V x * ψ (a x v)‖) ∧
      ∀ (ν : ℕ) (D : Set E), D ⊆ (Frame.D F) → ∀ C : ℝ, 0 ≤ C →
        (∀ x ∈ D, ∀ v : E, ∃ c : Fin 3 → ℝ,
          velocity x v = ∑ i, c i • patchedConeFrame K (ν : ℝ) 1 ((Frame.π F) x) i ∧
          ∀ i, |c i| ≤ C * ‖v‖) →
        let R := ‖ρ‖ * ‖ψ‖ * ‖unpack.toContinuousLinearMap‖
        ∀ x ∈ D, ‖a x‖ ≤ 3 * C * R * ‖formRows ν A ((Frame.π F) x) - formRows ν J ((Frame.π F) x)‖ ∧
          size a x ≤ 9 * C ^ 2 * R * ‖spatialRows ν A ((Frame.π F) x)‖ := by
  intro K U ρ ψ h A J F velocity
  obtain ⟨a,ha⟩ := pull h A J F
  refine ⟨a,ha.sm,ha.su,ha.coeff,ha.curv,equivariant h A F a ha,
    residual_identity h A F a ha,?_⟩
  intro ν D hD C hC hf
  exact pulled_control ν A J F a ha D hD C hC hf

private theorem checkedExpected :
  ∀ {K : Representative} {U : Set (Complement K)}
      (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ (A J : SmoothConnection K) (F : Frame U (readA ψ J)),
    let velocity := fun (x v : E) => mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v
    ∃ a : AM, (∀ x ∈ (Frame.D F), ContDiffAt ℝ ∞ a x) ∧
      (∀ x ∈ (Frame.D F), ∀ v, a x v ∈ su2) ∧
      (∀ x ∈ (Frame.D F), ∀ v, a x v = ρ (spin ((Frame.G F) x)
        (readA ψ A ((Frame.π F) x) (velocity x v) - readA ψ J ((Frame.π F) x) (velocity x v)))) ∧
      (∀ x ∈ (Frame.D F), ∀ v w, matrixFormCurvature a x v w =
        ρ (spin ((Frame.G F) x) (ψ (complementCurvature K A.val ((Frame.π F) x) (velocity x v) (velocity x w))))) ∧
      (∀ (T : E ≃ₗᵢ[ℝ] E) (σ : SU2), MapsTo T (Frame.D F) (Frame.D F) →
        (∀ x ∈ (Frame.D F), (Frame.π F) (T x) = (Frame.π F) x) →
        (∀ x ∈ (Frame.D F), (Frame.G F) (T x) = ψ σ.val * (Frame.G F) x) →
        ∀ x ∈ (Frame.D F), ∀ v, a (T x) (T v) = σ.val * a x v * (σ⁻¹ : SU2).val) ∧
      (∀ W : Set E, IsOpen W → W ⊆ (Frame.D F) →
        ∀ (V : E → ℍ) (g : Complement K → ℍ), (∀ p ∈ (Frame.π F) '' W, Smooth g p) →
        (∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x))) →
        ∀ x ∈ W, ∀ v, ‖δ (readA ψ J) (readA ψ A) g ((Frame.π F) x) (velocity x v)‖ =
          ‖fderiv ℝ V x v - V x * ψ (a x v)‖) ∧
      ∀ (ν : ℕ) (D : Set E), D ⊆ (Frame.D F) → ∀ C : ℝ, 0 ≤ C →
        (∀ x ∈ D, ∀ v : E, ∃ c : Fin 3 → ℝ,
          velocity x v = ∑ i, c i • patchedConeFrame K (ν : ℝ) 1 ((Frame.π F) x) i ∧
          ∀ i, |c i| ≤ C * ‖v‖) →
        let R := ‖ρ‖ * ‖ψ‖ * ‖unpack.toContinuousLinearMap‖
        ∀ x ∈ D, ‖a x‖ ≤ 3 * C * R * ‖formRows ν A ((Frame.π F) x) - formRows ν J ((Frame.π F) x)‖ ∧
          size a x ≤ 9 * C ^ 2 * R * ‖spatialRows ν A ((Frame.π F) x)‖ := pulled_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
