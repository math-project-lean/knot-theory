import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive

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

open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm

private abbrev E4 := Model 4
private abbrev Cov := E4 [⋀^Fin 1]→L[ℝ] ℂ
private abbrev Two := E4 [⋀^Fin 2]→L[ℝ] ℂ

/- Compute the wedge before evaluating on a frame. In particular the
   convention here is the unnormalised alternating derivative. -/
private theorem product_rule
    {n : ℕ} {l : E4 → ℝ}
    {B : E4 → E4 [⋀^Fin n]→L[ℝ] ℂ} {y : E4}
    (hl : DifferentiableAt ℝ l y) (hB : DifferentiableAt ℝ B y) :
    extDeriv (fun x => l x • B x) y =
      l y • extDeriv B y +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l y).smulRight (B y)) := by
  unfold extDeriv
  rw [fderiv_fun_smul hl hB,
    ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]

private theorem pair_wedge
    (L : E4 →L[ℝ] ℝ) (B : Cov) (u v : E4) :
    ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight B) ![u,v] =
      L u • B ![v] - L v • B ![u] := by
  let t : Fin 2 → E4 := ![u,v]
  have h₀ : (0 : Fin 2).removeNth t = ![v] := by
    funext i
    fin_cases i
    rfl
  have h₁ : (1 : Fin 2).removeNth t = ![u] := by
    funext i
    fin_cases i
    rfl
  change ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight B) t = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, h₀, h₁]
  norm_num [t, sub_eq_add_neg, ContinuousAlternatingMap.smul_apply]

private theorem cutoff_identity
    {l : E4 → ℝ} {B : E4 → Cov} (Z : E4 → Two) {y : E4}
    (hl : DifferentiableAt ℝ l y) (hB : DifferentiableAt ℝ B y) :
    let a := (fun x => l x • (Z x - extDeriv B x)) + extDeriv (fun x => l x • B x)
    a y = l y • Z y + ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ l y).smulRight (B y)) ∧
    ∀ u v : E4,
      a y ![u,v] = l y • Z y ![u,v] +
        (fderiv ℝ l y u • B y ![v] - fderiv ℝ l y v • B y ![u]) := by
  intro a
  have he : a y = l y • Z y + ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ l y).smulRight (B y)) := by
    dsimp only [a, Pi.add_apply]
    rw [product_rule hl hB, smul_sub, ← add_assoc, sub_add_cancel]
  refine ⟨he,?_⟩
  intro u v
  rw [he, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, pair_wedge]

private theorem smooth_d
    {n : ℕ} {O : Set E4} (hO : IsOpen O)
    {B : E4 → E4 [⋀^Fin n]→L[ℝ] ℂ} (hB : ContDiffOn ℝ ∞ B O) :
    ContDiffOn ℝ ∞ (extDeriv B) O := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := n) ℝ E4 ℂ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ B) O :=
    hB.fderiv_of_isOpen hO (by simp)
  exact L.contDiff.comp_contDiffOn hd

/- Differentiate the original expression. The exact correction drops
   out and the closedness supplied by the pullback removes d(dB). -/
private theorem cutoff_exterior
    {l : E4 → ℝ} {B : E4 → Cov} {Z : E4 → Two}
    {O : Set E4} (hO : IsOpen O)
    (hl : ContDiffOn ℝ ∞ l O) (hB : ContDiffOn ℝ ∞ B O)
    (hZ : ContDiffOn ℝ ∞ Z O) (hdB : ContDiffOn ℝ ∞ (extDeriv B) O)
    (hclosed : ∀ y ∈ O, extDeriv (extDeriv B) y = 0) :
    let a := (fun x => l x • (Z x - extDeriv B x)) + extDeriv (fun x => l x • B x)
    ContDiffOn ℝ ∞ a O ∧
    ∀ y ∈ O, extDeriv a y =
      l y • extDeriv Z y + ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ l y).smulRight (Z y - extDeriv B y)) := by
  intro a
  let T := fun x => Z x - extDeriv B x
  let R := fun x => l x • B x
  let S := fun x => l x • T x
  have hT : ContDiffOn ℝ ∞ T O := hZ.sub hdB
  have hR : ContDiffOn ℝ ∞ R O := hl.smul hB
  have hS : ContDiffOn ℝ ∞ S O := hl.smul hT
  have hdR := smooth_d hO hR
  refine ⟨hS.add hdR,?_⟩
  intro y hy
  have hne := hO.mem_nhds hy
  have h₁ := (hl.contDiffAt hne).differentiableAt (by simp)
  have h₂ := (hT.contDiffAt hne).differentiableAt (by simp)
  have h₃ := (hS.contDiffAt hne).differentiableAt (by simp)
  have h₄ := (hdR.contDiffAt hne).differentiableAt (by simp)
  have h₅ := (hZ.contDiffAt hne).differentiableAt (by simp)
  have h₆ := (hdB.contDiffAt hne).differentiableAt (by simp)
  have hzero : extDeriv (extDeriv R) y = 0 :=
    extDeriv_extDeriv_apply (hR.contDiffAt hne) (by simp)
  have hdiff : extDeriv T y = extDeriv Z y := by
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ E4 ℂ
    calc
      extDeriv T y = L (fderiv ℝ Z y - fderiv ℝ (extDeriv B) y) :=
        congrArg L (fderiv_fun_sub h₅ h₆)
      _ = extDeriv Z y - extDeriv (extDeriv B) y := map_sub L _ _
      _ = extDeriv Z y := by rw [hclosed y hy, sub_zero]
  change extDeriv (S + extDeriv R) y = _
  rw [extDeriv_add h₃ h₄, hzero, add_zero]
  change extDeriv (fun x => l x • T x) y = _
  rw [product_rule h₁ h₂, hdiff]

private theorem frame_read
    (a Z : Two) (B : Cov) (L : E4 →L[ℝ] ℝ)
    (d σ ρ : ℝ) (value : EuclideanSpace ℝ (Fin 3)) (f : Fin 4 → E4)
    (hL : L (f 0) = -(σ * ρ))
    (hLs : ∀ i : Fin 3, L (f i.succ) = 0)
    (hval : ∀ i : Fin 3, B ![f i.succ] = (value i : ℂ))
    (hread : ∀ u v : E4, a ![u,v] = d • Z ![u,v] +
      (L u • B ![v] - L v • B ![u])) :
    (∀ i : Fin 3, a ![f 0,f i.succ] =
      d • Z ![f 0,f i.succ] - (σ * ρ) • (value i : ℂ)) ∧
    (∀ i j : Fin 3, a ![f i.succ,f j.succ] = d • Z ![f i.succ,f j.succ]) ∧
    ∀ A : EuclideanSpace ℝ (Fin 3),
      (∀ i : Fin 3, Z ![f 0,f i.succ] = (A i : ℂ)) →
      (∀ i : Fin 3, ![Z ![f 2,f 3],Z ![f 3,f 1],Z ![f 1,f 2]] i = (A i : ℂ)) →
      (∀ i : Fin 3, a ![f 0,f i.succ] =
        ((d • A - (σ * ρ) • value) i : ℂ)) ∧
      (∀ i : Fin 3, ![a ![f 2,f 3],a ![f 3,f 1],a ![f 1,f 2]] i = ((d • A) i : ℂ)) := by
  have ht (i : Fin 3) : a ![f 0,f i.succ] =
      d • Z ![f 0,f i.succ] - (σ * ρ) • (value i : ℂ) := by
    rw [hread, hL, hLs, hval, zero_smul, sub_zero, neg_smul, sub_eq_add_neg]
  have hs (i j : Fin 3) : a ![f i.succ,f j.succ] = d • Z ![f i.succ,f j.succ] := by
    rw [hread, hLs i, hLs j, zero_smul, zero_smul, sub_zero, add_zero]
  refine ⟨ht,hs,?_⟩
  intro A hA hC
  constructor
  · intro i
    rw [ht, hA]
    simp [PiLp.sub_apply, PiLp.smul_apply, Complex.real_smul]
  · intro i
    have he : ![a ![f 2,f 3],a ![f 3,f 1],a ![f 1,f 2]] i =
        d • ![Z ![f 2,f 3],Z ![f 3,f 1],Z ![f 1,f 2]] i := by
      fin_cases i
      · exact hs 1 2
      · exact hs 2 0
      · exact hs 0 1
    rw [he, hC]
    simp [PiLp.smul_apply, Complex.real_smul]

theorem ordinary_end_cutoff_reads_its_actual_physical_germ :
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
  let g : TangentSpace (𝓡 3) q → Model 3 :=
    fun v => mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) q) q v;
  let lift := fun v => ((0 : ℝ), g v);
  let r := patchedConeFrame K (ν : ℝ) 1 q;
  let X := fun j => lift (r j);
  let V := EuclideanSpace ℝ (Fin 3);
  let value := fun t => ∑ i, w i t • valueRead K ν (b i).val q;
  let velocity := fun t => ∑ i, deriv (w i) t • valueRead K ν (b i).val q;
  let curl := fun t => ∑ i, w i t •
    (let T := jetRead K ν hn (b i).val q
     (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2), T (0,1) - T (1,0)] : V));
  ∀ (O : Set (Model 4)) (J : Model 4 → P) (z : Model 4)
    (t σ : ℝ) (f : Fin 4 → Model 4),
    IsOpen O → z ∈ O → ContDiffOn ℝ ∞ J O → MapsTo J O U →
    J z = (t,x) →
    fderiv ℝ J z (f 0) = (σ,0) →
    (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = X i) →
    let B₀ := fun y => (B (J y)).compContinuousLinearMap (fderiv ℝ J y)
    ∀ (l : Model 4 → ℝ) (ρ : ℝ),
      ContDiffOn ℝ ∞ l O →
      fderiv ℝ l z (f 0) = -(σ * ρ) →
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) →
    ∀ Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ Z O →
      let a := (fun y => l y • (Z y - extDeriv B₀ y)) + extDeriv (fun y => l y • B₀ y)
      let c := fun y => l y • Z y + ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ l y).smulRight (B₀ y))
      ContDiffOn ℝ ∞ B₀ O ∧
      ContDiffOn ℝ ∞ a O ∧
      ContDiffOn ℝ ∞ c O ∧
      a =ᶠ[𝓝 z] c ∧
      (∀ᶠ y in 𝓝 z, ∀ u v : Model 4,
        a y ![u,v] = l y • Z y ![u,v] +
          (fderiv ℝ l y u • B (J y) ![fderiv ℝ J y v] -
           fderiv ℝ l y v • B (J y) ![fderiv ℝ J y u])) ∧
      (∀ᶠ y in 𝓝 z, extDeriv a y = l y • extDeriv Z y +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
      B₀ z ![f 0] = 0 ∧
      (∀ i : Fin 3, B₀ z ![f i.succ] = (value t i : ℂ)) ∧
      (∀ i : Fin 3, extDeriv B₀ z ![f 0,f i.succ] = σ • (velocity t i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B₀ z ![f 2,f 3],extDeriv B₀ z ![f 3,f 1],
          extDeriv B₀ z ![f 1,f 2]] i = (curl t i : ℂ)) ∧
      (∀ i : Fin 3, a z ![f 0,f i.succ] =
        l z • Z z ![f 0,f i.succ] - (σ * ρ) • (value t i : ℂ)) ∧
      (∀ i j : Fin 3, a z ![f i.succ,f j.succ] = l z • Z z ![f i.succ,f j.succ]) ∧
      ∀ a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
        a₀ =ᶠ[𝓝 z] c →
        a₀ =ᶠ[𝓝 z] a ∧
        ContDiffAt ℝ ∞ a₀ z ∧
        (∀ᶠ y in 𝓝 z, extDeriv a₀ y = l y • extDeriv Z y +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
        extDeriv a₀ z = l z • extDeriv Z z +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z)) ∧
        ∀ A : V,
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) →
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) →
          (∀ i : Fin 3, a₀ z ![f 0,f i.succ] =
            ((l z • A - (σ * ρ) • value t) i : ℂ)) ∧
          (∀ i : Fin 3, ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i =
            ((l z • A) i : ℂ)) := by
  classical
  intro K ν hn m b w hw q e x E L P U spaceProj B g lift r X V value velocity curl
    O J z t σ f hO hz hJ hmap hc htime hspace B₀
    l ρ hl ht hs Z hZ a c
  obtain ⟨hB,_,hdB,_,hclosed,_,_,_,_,_,_,hzero,hval,hvel,_,hcurl⟩ :=
    ordinary_end_pullback_reads_its_actual_physical_primitive
      K ν hn m b w hw q O J z t σ f hO hz hJ hmap hc htime hspace
  obtain ⟨ha,hda⟩ := cutoff_exterior hO hl hB hZ hdB hclosed
  have hloc (y : Model 4) (hy : y ∈ O) :
      a y = c y ∧
      ∀ u v : Model 4,
        a y ![u,v] = l y • Z y ![u,v] +
          (fderiv ℝ l y u • B₀ y ![v] - fderiv ℝ l y v • B₀ y ![u]) := by
    have hne := hO.mem_nhds hy
    exact cutoff_identity Z ((hl.contDiffAt hne).differentiableAt (by simp))
      ((hB.contDiffAt hne).differentiableAt (by simp))
  have hg : a =ᶠ[𝓝 z] c := by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact (hloc y hy).1
  have hcs : ContDiffOn ℝ ∞ c O :=
    ha.congr (fun y hy => (hloc y hy).1.symm)
  have hone (y v : Model 4) :
      B₀ y ![v] = B (J y) ![fderiv ℝ J y v] := by
    change B (J y) (fderiv ℝ J y ∘ ![v]) = _
    apply congrArg (B (J y))
    funext i
    fin_cases i
    rfl
  obtain ⟨hmix,hspatial,hA⟩ :=
    frame_read (a z) (Z z) (B₀ z) (fderiv ℝ l z) (l z) σ ρ (value t) f
      ht hs hval (hloc z hz).2
  refine ⟨hB,ha,hcs,hg,?_,?_,hzero,hval,hvel,hcurl,hmix,hspatial,?_⟩
  · filter_upwards [hO.mem_nhds hz] with y hy
    intro u v
    rw [(hloc y hy).2 u v, hone, hone]
  · filter_upwards [hO.mem_nhds hz] with y hy
    exact hda y hy
  · intro a₀ h₀
    have hsame : a₀ =ᶠ[𝓝 z] a := h₀.trans hg.symm
    have hat : ContDiffAt ℝ ∞ a z := ha.contDiffAt (hO.mem_nhds hz)
    have hdg : extDeriv a₀ =ᶠ[𝓝 z] extDeriv a := by
      filter_upwards [hsame.eventuallyEq_nhds] with y hy
      unfold extDeriv
      rw [hy.fderiv_eq]
    have hformula : ∀ᶠ y in 𝓝 z, extDeriv a₀ y =
        l y • extDeriv Z y + ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y)) := by
      filter_upwards [hdg, hO.mem_nhds hz] with y hy hyO
      exact hy.trans (hda y hyO)
    refine ⟨hsame,hat.congr_of_eventuallyEq hsame,hformula,hformula.self_of_nhds,?_⟩
    rw [hsame.eq_of_nhds]
    exact hA

private theorem checkedExpected :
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
  let g : TangentSpace (𝓡 3) q → Model 3 :=
    fun v => mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) q) q v;
  let lift := fun v => ((0 : ℝ), g v);
  let r := patchedConeFrame K (ν : ℝ) 1 q;
  let X := fun j => lift (r j);
  let V := EuclideanSpace ℝ (Fin 3);
  let value := fun t => ∑ i, w i t • valueRead K ν (b i).val q;
  let velocity := fun t => ∑ i, deriv (w i) t • valueRead K ν (b i).val q;
  let curl := fun t => ∑ i, w i t •
    (let T := jetRead K ν hn (b i).val q
     (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2), T (0,1) - T (1,0)] : V));
  ∀ (O : Set (Model 4)) (J : Model 4 → P) (z : Model 4)
    (t σ : ℝ) (f : Fin 4 → Model 4),
    IsOpen O → z ∈ O → ContDiffOn ℝ ∞ J O → MapsTo J O U →
    J z = (t,x) →
    fderiv ℝ J z (f 0) = (σ,0) →
    (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = X i) →
    let B₀ := fun y => (B (J y)).compContinuousLinearMap (fderiv ℝ J y)
    ∀ (l : Model 4 → ℝ) (ρ : ℝ),
      ContDiffOn ℝ ∞ l O →
      fderiv ℝ l z (f 0) = -(σ * ρ) →
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) →
    ∀ Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ Z O →
      let a := (fun y => l y • (Z y - extDeriv B₀ y)) + extDeriv (fun y => l y • B₀ y)
      let c := fun y => l y • Z y + ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ l y).smulRight (B₀ y))
      ContDiffOn ℝ ∞ B₀ O ∧
      ContDiffOn ℝ ∞ a O ∧
      ContDiffOn ℝ ∞ c O ∧
      a =ᶠ[𝓝 z] c ∧
      (∀ᶠ y in 𝓝 z, ∀ u v : Model 4,
        a y ![u,v] = l y • Z y ![u,v] +
          (fderiv ℝ l y u • B (J y) ![fderiv ℝ J y v] -
           fderiv ℝ l y v • B (J y) ![fderiv ℝ J y u])) ∧
      (∀ᶠ y in 𝓝 z, extDeriv a y = l y • extDeriv Z y +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
      B₀ z ![f 0] = 0 ∧
      (∀ i : Fin 3, B₀ z ![f i.succ] = (value t i : ℂ)) ∧
      (∀ i : Fin 3, extDeriv B₀ z ![f 0,f i.succ] = σ • (velocity t i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B₀ z ![f 2,f 3],extDeriv B₀ z ![f 3,f 1],
          extDeriv B₀ z ![f 1,f 2]] i = (curl t i : ℂ)) ∧
      (∀ i : Fin 3, a z ![f 0,f i.succ] =
        l z • Z z ![f 0,f i.succ] - (σ * ρ) • (value t i : ℂ)) ∧
      (∀ i j : Fin 3, a z ![f i.succ,f j.succ] = l z • Z z ![f i.succ,f j.succ]) ∧
      ∀ a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
        a₀ =ᶠ[𝓝 z] c →
        a₀ =ᶠ[𝓝 z] a ∧
        ContDiffAt ℝ ∞ a₀ z ∧
        (∀ᶠ y in 𝓝 z, extDeriv a₀ y = l y • extDeriv Z y +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
        extDeriv a₀ z = l z • extDeriv Z z +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z)) ∧
        ∀ A : V,
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) →
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) →
          (∀ i : Fin 3, a₀ z ![f 0,f i.succ] =
            ((l z • A - (σ * ρ) • value t) i : ℂ)) ∧
          (∀ i : Fin 3, ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i =
            ((l z • A) i : ℂ)) := ordinary_end_cutoff_reads_its_actual_physical_germ

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
