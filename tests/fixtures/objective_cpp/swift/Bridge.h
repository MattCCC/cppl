/* The Objective-C interface Swift calls: an ordinary Objective-C header, with
 * no C++L, implemented by bridge.mm (RFC 0032 CLI-033). */

#import <Foundation/Foundation.h>

@interface CPLBridge : NSObject
+ (int)clampedScale:(int)value;
@end
