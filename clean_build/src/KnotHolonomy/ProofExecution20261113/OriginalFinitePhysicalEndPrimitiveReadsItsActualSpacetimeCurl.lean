import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCovectorHasItsActualExteriorJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261113
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (Core tensor valueRead jetRead)

open OriginalPhysicalEndCovectorHasItsActualExteriorJet

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalEndPrimitiveReadsItsActualSpacetimeCurl

open private exterior_pair from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCovectorHasItsActualExteriorJet

private abbrev Space := Model 3
private abbrev Cylinder := ℝ × Space
private abbrev Form := Cylinder [⋀^Fin 1]→L[ℝ] ℂ

private def extension (L : Space → Space →L[ℝ] ℝ) (z : Cylinder) : Form :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Cylinder ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp ((L z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space)))

private theorem extension_smooth
    {L : Space → Space →L[ℝ] ℝ} {U : Set Space} (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (extension L) ((Set.univ : Set ℝ) ×ˢ U) := by
  let V := (Set.univ : Set ℝ) ×ˢ U
  let spaceProj := ContinuousLinearMap.snd ℝ ℝ Space
  let C := Complex.ofRealCLM
  let I := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := Cylinder) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞ (fun z : Cylinder => L z.2) V :=
    hL.comp spaceProj.contDiff.contDiffOn (fun _ hz => hz.2)
  have hp : ContDiffOn ℝ ∞ (fun z : Cylinder => (L z.2).comp spaceProj) V :=
    hs.clm_comp (contDiffOn_const (c := spaceProj))
  have hc : ContDiffOn ℝ ∞ (fun z : Cylinder => C.comp ((L z.2).comp spaceProj)) V :=
    (contDiffOn_const (c := C)).clm_comp hp
  exact I.contDiff.comp_contDiffOn hc

private theorem sum_read {m : ℕ}
    (L : Fin m → Space → Space →L[ℝ] ℝ) (w : Fin m → ℝ → ℝ)
    (z v : Cylinder) :
    (∑ i, w i z.1 • extension (L i) z) ![v] =
      ∑ i, w i z.1 • ((L i z.2 v.2 : ℝ) : ℂ) := by
  rw [ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/- Differentiate the real coefficient before including it in the complex
   line. This retains the two product terms separately in each direction. -/
private theorem one_read_derivative
    (w : ℝ → ℝ) (h : Space → ℝ)
    (z u : Cylinder) (hw : DifferentiableAt ℝ w z.1)
    (hh : DifferentiableAt ℝ h z.2) :
    fderiv ℝ (fun y : Cylinder => w y.1 • (h y.2 : ℂ)) z u =
      w z.1 • ((fderiv ℝ h z.2 u.2 : ℝ) : ℂ) +
        (deriv w z.1 * u.1) • (h z.2 : ℂ) := by
  let timeProj := ContinuousLinearMap.fst ℝ ℝ Space
  let spaceProj := ContinuousLinearMap.snd ℝ ℝ Space
  let C := Complex.ofRealCLM
  have hw' : HasFDerivAt (fun y : Cylinder => w y.1)
      (deriv w z.1 • timeProj) z :=
    hw.hasDerivAt.comp_hasFDerivAt z timeProj.hasFDerivAt
  have hh' : HasFDerivAt (fun y : Cylinder => (h y.2 : ℂ))
      (C.comp ((fderiv ℝ h z.2).comp spaceProj)) z :=
    C.hasFDerivAt.comp z (hh.hasFDerivAt.comp z spaceProj.hasFDerivAt)
  exact DFunLike.congr_fun (hw'.smul hh').fderiv u

private theorem weighted_read_derivative {m : ℕ}
    (L : Fin m → Space → Space →L[ℝ] ℝ) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (z : Cylinder) (hL : ∀ i, ContDiffAt ℝ ∞ (L i) z.2)
    (u v : Cylinder) :
    fderiv ℝ (fun y : Cylinder => (∑ i, w i y.1 • extension (L i) y) ![v]) z u =
      ∑ i, (w i z.1 • ((fderiv ℝ (fun p => L i p v.2) z.2 u.2 : ℝ) : ℂ) +
        (deriv (w i) z.1 * u.1) • ((L i z.2 v.2 : ℝ) : ℂ)) := by
  let h (i : Fin m) (p : Space) := L i p v.2
  let F (i : Fin m) (y : Cylinder) := w i y.1 • (h i y.2 : ℂ)
  have hh (i : Fin m) : ContDiffAt ℝ ∞ (h i) z.2 :=
    (hL i).clm_apply (contDiffAt_const (c := v.2))
  have hF (i : Fin m) : DifferentiableAt ℝ (F i) z := by
    have h₁ : ContDiffAt ℝ ∞ (fun y : Cylinder => w i y.1) z :=
      ((hw i).comp contDiff_fst).contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun y : Cylinder => (h i y.2 : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hh i).comp z contDiff_snd.contDiffAt)
    exact (h₁.smul h₂).differentiableAt (by simp)
  have heq : (fun y : Cylinder => (∑ i, w i y.1 • extension (L i) y) ![v]) =
      fun y => ∑ i, F i y := funext fun y => sum_read L w y v
  rw [heq, fderiv_fun_sum (A := F) (fun i _ => hF i), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact one_read_derivative (w i) (h i) z u
    ((hw i).differentiable (by simp) _) ((hh i).differentiableAt (by simp))

private theorem mixed_pair {m : ℕ}
    (L : Fin m → Space → Space →L[ℝ] ℝ) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (z : Cylinder) (hL : ∀ i, ContDiffAt ℝ ∞ (L i) z.2)
    (hB : DifferentiableAt ℝ
      (fun y : Cylinder => ∑ i, w i y.1 • extension (L i) y) z)
    (v : Space) :
    extDeriv (fun y : Cylinder => ∑ i, w i y.1 • extension (L i) y) z ![(1,0),(0,v)] =
      ∑ i, deriv (w i) z.1 • ((L i z.2 v : ℝ) : ℂ) := by
  rw [exterior_pair hB, weighted_read_derivative L w hw z hL]
  have ht : (fun y : Cylinder => (∑ i, w i y.1 • extension (L i) y) ![(1,0)]) =
      fun _ => (0 : ℂ) := by
    funext y
    rw [sum_read L w y (1,0)]
    simp
  rw [ht, fderiv_const_apply]
  simp

private theorem space_pair {m : ℕ}
    (L : Fin m → Space → Space →L[ℝ] ℝ) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (z : Cylinder) (hL : ∀ i, ContDiffAt ℝ ∞ (L i) z.2)
    (hB : DifferentiableAt ℝ
      (fun y : Cylinder => ∑ i, w i y.1 • extension (L i) y) z)
    (u v : Space) :
    let A := fun i y => ContinuousAlternatingMap.ofSubsingleton ℝ Space ℝ (0 : Fin 1) (L i y)
    (∀ i, DifferentiableAt ℝ (A i) z.2) →
    extDeriv (fun y : Cylinder => ∑ i, w i y.1 • extension (L i) y) z ![(0,u),(0,v)] =
      ∑ i, w i z.1 • ((extDeriv (A i) z.2 ![u,v] : ℝ) : ℂ) := by
  intro A hA
  rw [exterior_pair hB, weighted_read_derivative L w hw z hL,
    weighted_read_derivative L w hw z hL, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [exterior_pair (hA i) u v, Complex.ofReal_sub, smul_sub]
  simp only [mul_zero, zero_smul, add_zero]
  rfl

private theorem sum_component {m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin 3)) (c : Fin m → ℝ) (j : Fin 3) :
    (∑ i, c i • (v i j : ℂ)) = (((∑ i, c i • v i) j : ℝ) : ℂ) := by
  let φ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  change _ = φ (∑ i, c i • v i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_smul φ (c i) (v i)).symm

theorem finite_physical_end_primitive_reads_its_actual_spacetime_curl :
  ∀ (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ),
  (∀ i, ContDiff ℝ ∞ (w i)) →
  ∀ q : Complement K,
  let e := extChartAt (𝓡 3) q;
  let x := e q;
  let E : ∀ z : Model 3, Model 3 →L[ℝ] TangentSpace (𝓡 3) (e.symm z) :=
    fun z => mfderivWithin (𝓡 3) (𝓡 3) e.symm e.target z;
  let L := fun i z => ((b i).val (e.symm z)).comp (E z);
  let P := ℝ × Model 3;
  let U : Set P := Set.univ ×ˢ e.target;
  let spaceProj := ContinuousLinearMap.snd ℝ ℝ (Model 3);
  let B : P → P [⋀^Fin 1]→L[ℝ] ℂ := fun z =>
    ∑ i, w i z.1 • ContinuousAlternatingMap.ofSubsingleton ℝ P ℂ (0 : Fin 1)
      (Complex.ofRealCLM.comp ((L i z.2).comp spaceProj));
  let dt : P := (1,0);
  let f : TangentSpace (𝓡 3) q → Model 3 :=
    fun v => mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) q) q v;
  let lift := fun v => ((0 : ℝ), f v);
  let r := patchedConeFrame K (ν : ℝ) 1 q;
  let X := fun j => lift (r j);
  let V := EuclideanSpace ℝ (Fin 3);
  let value := fun t => ∑ i, w i t • valueRead K ν (b i).val q;
  let velocity := fun t => ∑ i, deriv (w i) t • valueRead K ν (b i).val q;
  let curl := fun t => ∑ i, w i t •
    (let T := jetRead K ν hn (b i).val q
     (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2), T (0,1) - T (1,0)] : V));
  ContDiffOn ℝ ∞ B U ∧
  (∀ z ∈ U, ContDiffAt ℝ ∞ B z) ∧
  (∀ z v : P, B z ![v] =
    ∑ i, w i z.1 • (((b i).val (e.symm z.2) (E z.2 v.2) : ℝ) : ℂ)) ∧
  (∀ z : P, B z ![dt] = 0) ∧
  (∀ t : ℝ, ∀ v : TangentSpace (𝓡 3) q,
    B (t,x) ![lift v] = ∑ i, w i t • (((b i).val q v : ℝ) : ℂ)) ∧
  (∀ t : ℝ, ∀ v : TangentSpace (𝓡 3) q,
    extDeriv B (t,x) ![dt,lift v] =
      ∑ i, deriv (w i) t • (((b i).val q v : ℝ) : ℂ)) ∧
  (∀ t : ℝ, ∀ u v : TangentSpace (𝓡 3) q,
    let J := fun i => jetAt ℝ (BoundaryConeMetric.metric K (ν : ℝ) hn)
      (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ) (tensor (b i).val) 1 q
    extDeriv B (t,x) ![lift u,lift v] =
      ∑ i, w i t • ((J i ![u,v] - J i ![v,u] : ℝ) : ℂ)) ∧
  ∀ t : ℝ,
    (∀ j : Fin 3, B (t,x) ![X j] = (value t j : ℂ)) ∧
    (∀ j : Fin 3, extDeriv B (t,x) ![dt,X j] = (velocity t j : ℂ)) ∧
    extDeriv B (t,x) ![X 1,X 2] = (curl t 0 : ℂ) ∧
    extDeriv B (t,x) ![X 2,X 0] = (curl t 1 : ℂ) ∧
    extDeriv B (t,x) ![X 0,X 1] = (curl t 2 : ℂ) := by
  classical
  intro K ν hn m b w hw q e x E L P U spaceProj B dt f lift r X V value velocity curl
  let A := fun i y => ContinuousAlternatingMap.ofSubsingleton ℝ Space ℝ (0 : Fin 1) (L i y)
  have hM (i : Fin m) := physical_end_covector_has_its_actual_exterior_jet K ν hn (b i) q
  have hL (i : Fin m) : ContDiffOn ℝ ∞ (L i) e.target := (hM i).1
  have hx : x ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hopen : IsOpen e.target := isOpen_extChartAt_target q
  have hLx (i : Fin m) : ContDiffAt ℝ ∞ (L i) x :=
    (hL i).contDiffAt (hopen.mem_nhds hx)
  have hAx (i : Fin m) : DifferentiableAt ℝ (A i) x :=
    ((hM i).2.2.1).differentiableAt (by simp)
  have hvalue (i : Fin m) (v : TangentSpace (𝓡 3) q) :
      L i x (f v) = (b i).val q v := (hM i).2.2.2.2.1 v
  have hB : ContDiffOn ℝ ∞ B U := by
    change ContDiffOn ℝ ∞ (fun z : Cylinder => ∑ i, w i z.1 • extension (L i) z) U
    apply ContDiffOn.sum
    intro i _
    have hc : ContDiffOn ℝ ∞ (fun z : Cylinder => w i z.1) U :=
      ((hw i).comp contDiff_fst).contDiffOn
    exact hc.smul (extension_smooth (hL i))
  have hU : IsOpen U := isOpen_univ.prod hopen
  have hAt (z : P) (hz : z ∈ U) : ContDiffAt ℝ ∞ B z :=
    hB.contDiffAt (hU.mem_nhds hz)
  have hcenter (t : ℝ) : DifferentiableAt ℝ B (t,x) :=
    (hAt (t,x) ⟨Set.mem_univ t,hx⟩).differentiableAt (by simp)
  have htime (z : P) : B z ![dt] = 0 := by
    calc
      _ = ∑ i, w i z.1 • ((L i z.2 (0 : Space) : ℝ) : ℂ) := sum_read L w z dt
      _ = 0 := by simp
  have hval (t : ℝ) (v : TangentSpace (𝓡 3) q) :
      B (t,x) ![lift v] = ∑ i, w i t • (((b i).val q v : ℝ) : ℂ) := by
    calc
      _ = ∑ i, w i t • ((L i x (f v) : ℝ) : ℂ) := sum_read L w (t,x) (lift v)
      _ = _ := by simp only [hvalue]
  have hdt (t : ℝ) (v : TangentSpace (𝓡 3) q) :
      extDeriv B (t,x) ![dt,lift v] =
        ∑ i, deriv (w i) t • (((b i).val q v : ℝ) : ℂ) := by
    calc
      _ = ∑ i, deriv (w i) t • ((L i x (f v) : ℝ) : ℂ) :=
        mixed_pair L w hw (t,x) hLx (hcenter t) (f v)
      _ = _ := by simp only [hvalue]
  let J := fun i => jetAt ℝ (BoundaryConeMetric.metric K (ν : ℝ) hn)
    (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ) (tensor (b i).val) 1 q
  have hspace (t : ℝ) (u v : TangentSpace (𝓡 3) q) :
      extDeriv B (t,x) ![lift u,lift v] =
        ∑ i, w i t • ((J i ![u,v] - J i ![v,u] : ℝ) : ℂ) := by
    calc
      _ = ∑ i, w i t • ((extDeriv (A i) x ![f u,f v] : ℝ) : ℂ) :=
        space_pair L w hw (t,x) hLx (hcenter t) (f u) (f v) hAx
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : extDeriv (A i) x ![f u,f v] = J i ![u,v] - J i ![v,u] :=
          (hM i).2.2.2.2.2.2.1 u v
        rw [hi]
  refine ⟨hB, hAt, sum_read L w, htime, hval, hdt, hspace, ?_⟩
  intro t
  let Z := fun i => valueRead K ν (b i).val q
  let T := fun i => jetRead K ν hn (b i).val q
  let Y := fun i =>
    (WithLp.toLp 2 ![T i (1,2) - T i (2,1), T i (2,0) - T i (0,2),
      T i (0,1) - T i (1,0)] : V)
  have hv (j : Fin 3) : B (t,x) ![X j] = (value t j : ℂ) :=
    (hval t (r j)).trans (sum_component Z (fun i => w i t) j)
  have hd (j : Fin 3) : extDeriv B (t,x) ![dt,X j] = (velocity t j : ℂ) :=
    (hdt t (r j)).trans (sum_component Z (fun i => deriv (w i) t) j)
  have hc (j k l : Fin 3) (h : ∀ i, T i (j,k) - T i (k,j) = Y i l) :
      extDeriv B (t,x) ![X j,X k] = (curl t l : ℂ) := by
    calc
      _ = ∑ i, w i t • ((T i (j,k) - T i (k,j) : ℝ) : ℂ) :=
        hspace t (r j) (r k)
      _ = ∑ i, w i t • ((Y i l : ℝ) : ℂ) := by simp only [h]
      _ = _ := sum_component Y (fun i => w i t) l
  exact ⟨hv, hd, hc 1 2 0 (fun _ => rfl), hc 2 0 1 (fun _ => rfl),
    hc 0 1 2 (fun _ => rfl)⟩

end KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalEndPrimitiveReadsItsActualSpacetimeCurl
