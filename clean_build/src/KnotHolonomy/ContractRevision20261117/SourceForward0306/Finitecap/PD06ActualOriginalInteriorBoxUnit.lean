import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalSeamInteriorPointUnit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06TrueInteriorWitnessInEveryCut
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open GC01 GC02 PD04 PD05
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
private theorem seamDataT2 {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (T : GC01Data x d n hn) : T2Space (ActualAuxiliaryDouble x d n hn) := by
  have cert := T.certificate
  unfold ActualDoubleCertificate at cert
  dsimp only at cert
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hT,_⟩ := cert
  exact hT
private theorem actualSeamSignAtAxis (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    let B := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (e : OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates)
      (p : B) (G : C(V 4,CapFilledCarrier x d n)) (s r ε : ℝ),
      e (capShellMaps B G true (normalAxis s)) = (chartAt Raw3 p p+r • tanCube (tangentialProjection (normalAxis s)),inwardTime ε (normalAxis s)) →
      actualDoubleGeneratorCalibration x d n hn (.inr p) (e (capShellMaps B G true (normalAxis s))) =
        actualBoundaryCoordinateCalibration x d n hn p (chartAt Raw3 p p) := by
  dsimp only
  letI := actualBoundaryChartedSpace x d n hn
  intro e p G s r ε clock
  rw [clock,normalAxis_zeroTan]
  have z : tanCube (0:V 3) = 0 := by ext j;simp [tanCube,unitClamp]
  rw [z,smul_zero,add_zero];rfl
private theorem axisInsideCube (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) : ∀ i,|normalAxis s i|<1 := by
  intro i;fin_cases i
  · norm_num [normalAxis]
  · norm_num [normalAxis]
  · norm_num [normalAxis]
  · exact abs_lt.mpr hs
private theorem signedClockUnit {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X DoubleCoordinates) (g : C(V 4,X)) (sub : ∀ y,g y ∈ e.source)
    (s b : ℝ) (eq : -s=b) (hh : s^2=1) (u : Raw3) (r ε : ℝ) (hr : 0<r) (he : 0<ε)
    (clock : ∀ y,e (g y) = (u+r • tanCube (tangentialProjection y),inwardTime ε y))
    (a : ℝ) (ha : a ∈ Ioo (-1:ℝ) 1) :
    let q := g (normalAxis a)
    let Q := convertChartModel tangentNormalSplit4.symm (signedNativePointChart e s hh)
    ∃ (hg : MapsTo g wall {q}ᶜ) (hq : q ∈ Q.source),
      physicalChartToZero 4 Q q hq (integralRelativeHomologyMap 4 g hg (signInteger b • wallCubeClass)) = literalFourClass := by
  subst b
  exact physicalSeamBox_recovers_original_unit e g sub s hh u r ε hr he
    (fun y => congrArg tangentNormalSplit4.symm (clock y)) _ (axisInsideCube a ha)
theorem seamInteriorRead (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    [T2Space (ActualAuxiliaryDouble x d n hn)] :
    let B := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates)
      (laws : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas)
      (ε : ℝ) (_ : 0<ε) (p : B) (r : ℝ) (_ : 0<r) (G : C(V 4,CapFilledCarrier x d n)),
      let g := capShellMaps B G true
      (∀ y,g y ∈ (Gen (.inr p)).source ∧ Gen (.inr p) (g y) = (chartAt Raw3 p p + r • tanCube (tangentialProjection y),inwardTime ε y)) →
      ∀ (s : ℝ),s ∈ Ioo (-1:ℝ) 1 →
        let q := g (normalAxis s)
        let σ := actualDoubleGeneratorCalibration x d n hn (.inr p) (Gen (.inr p) q)
        let e := convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen (.inr p)) σ (laws.2.1 _ _))
        ∃ (hg : MapsTo g wall {q}ᶜ) (hq : q ∈ e.source),
          physicalChartToZero 4 e q hq (integralRelativeHomologyMap 4 g hg
            (signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p)) • wallCubeClass)) = literalFourClass := by
  dsimp only
  let B := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  intro Gen laws ε he p r hr G clock s hs
  let g := capShellMaps B G true
  let σ := actualDoubleGeneratorCalibration x d n hn (.inr p) (Gen (.inr p) (g (normalAxis s)))
  have signEq : -σ = SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p) := congrArg Neg.neg (actualSeamSignAtAxis x d n hn (Gen (.inr p)) p G s r ε (clock (normalAxis s)).2)
  exact signedClockUnit (Gen (.inr p)) g (fun y => (clock y).1) σ _ signEq (laws.2.1 _ _) (chartAt Raw3 p p) r ε hr he (fun y => (clock y).2) s hs
theorem actualCap_labelledInteriorUnit (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    let T := actualGC01Data x d n hn
    letI : T2Space M := seamDataT2 T
    letI := actualBoundaryChartedSpace x d n hn
    ∃ (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph M DoubleCoordinates),
      ∃ laws : ProducedGeneratorOrientationLaws x d n hn Gen T.atlas,
      ∃ (ε : ℝ),0<ε ∧ ∀ p : B,∃ (r : ℝ),0<r ∧ ∃ (f : C(V 3,B)) (G : C(V 4,CapFilledCarrier x d n)),
        f 0=p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p+r • tanCube y) ∧ (∀ y,G y ∈ B ↔ inwardTime ε y=0) ∧
        (∀ y,y 3= -1 → G y=(f (tangentialProjection y)).val) ∧
        let g := capShellMaps B G true
        (∀ y, g y ∈ (Gen (.inr p)).source ∧ Gen (.inr p) (g y) = (chartAt Raw3 p p + r • tanCube (tangentialProjection y),inwardTime ε y)) ∧
        ∀ s : ℝ,s ∈ Ioo (-1:ℝ) 1 →
          let q := g (normalAxis s)
          let σ := actualDoubleGeneratorCalibration x d n hn (.inr p) (Gen (.inr p) q)
          let e := convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen (.inr p)) σ (laws.2.1 _ _))
          ∃ (hg : MapsTo g wall {q}ᶜ) (hq : q ∈ e.source),
            physicalChartToZero 4 e q hq (integralRelativeHomologyMap 4 g hg
              (signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p)) • wallCubeClass)) = literalFourClass := by
  dsimp only
  let B := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  let T := actualGC01Data x d n hn
  have cert := T.certificate
  unfold ActualDoubleCertificate at cert
  dsimp only at cert
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hT,_⟩ := cert
  letI : T2Space (ActualAuxiliaryDouble x d n hn) := hT
  obtain ⟨ε,he,γ,Gen,laws,allp⟩ := actualCap_trueSeamCube x d n hn
  refine ⟨Gen,laws,ε,he,?_⟩;intro p
  obtain ⟨r,hr,f,G,f0,fval,_,mem,bot,clock⟩ := allp p
  refine ⟨r,hr,f,G,f0,fval,mem,bot,clock,?_⟩;intro s hs
  exact seamInteriorRead x d n hn Gen laws ε he p r hr G clock s hs
#print axioms actualCap_labelledInteriorUnit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
