import SwitchBound
import DyadicBound
namespace Antihydra

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checked_terminal : (let result := blocks switchCounter 7 10 (8,0)
    result.2 && decide (result.1.2 = 32747)) = true := by decide +kernel

end Antihydra
